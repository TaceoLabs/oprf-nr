use super::{blinded_query::blinded_query_inner, dlog::verify_dlog_equality};
use babyjubjub::{BabyJubJubPoint, BabyJubJubPointInSubgroup, BabyJubJubScalarFieldElement};

/// Generates a proof of the full construction, including the initial query proof generation, the Chaum-Pedersen dlog equality proof verification, the unblinding verification, and the final output. For further details we refer to https://github.com/TaceoLabs/oprf-service/blob/main/docs/oprf.pdf
/// Inputs:
/// `beta`: blinding randomness provided by the client.
/// `oprf_pk`: OPRF public key.
/// `dlog_e`, `dlog_s`: Chaum-Pedersen DLog equality proof inputs.
/// `oprf_response`: Unblinded OPRF response (provided by the client to avoid in-circuit inversion).
/// `client_input`: Original client input.
/// `ds_dlog`: Domain separator for the DLog equality proof.
/// `ds_out`: Domain separator for final output.
pub fn verified_oprf(
    beta: Field,
    oprf_pk: BabyJubJubPointInSubgroup,
    dlog_e: Field,
    dlog_s: Field,
    oprf_response: BabyJubJubPoint,
    client_input: Field,
    ds_dlog: Field,
    ds_out: Field,
) -> Field {
    // Validate beta once and reuse the bits
    assert(beta != 0, "Beta cannot be zero");
    let beta_bits = BabyJubJubScalarFieldElement::new(beta).to_le_bits();

    // Show that the original query was computed correctly
    let b_q = blinded_query_inner(beta_bits, client_input);

    // Verify that the user unblinded correctly
    // This checks that: oprf_response * beta === oprf_response_blinded
    let oprf_response_blinded_in_subgroup = verify_unblinding_of_response(oprf_response, beta_bits);

    // Check the dlog equality proof
    verify_dlog_equality(
        dlog_e,
        dlog_s,
        oprf_pk,
        b_q,
        oprf_response_blinded_in_subgroup,
        ds_dlog,
    );

    // Compute the final output using the unblinded oprf_response
    generate_output(client_input, oprf_response, ds_out)
}

// Generates the final output as output = Poseidon2(DS_out,query, oprf_response.x, oprf_response.y), where DS_out is a domain separator.
pub fn generate_output(query: Field, oprf_response: BabyJubJubPoint, ds_out: Field) -> Field {
    let state = std::hash::poseidon2_permutation::<4>([
        ds_out,
        query,
        oprf_response.x(),
        oprf_response.y(),
    ]);

    state[1]
}

/// Recomputes oprf_response_blinded from oprf_response and beta, and verifies that the response is in the prime order subgroup.
/// This ensures that the response is valid and prevents malleability attacks. Returns the unblinded response as a point in the prime order subgroup if verification succeeds.
pub fn verify_unblinding_of_response(
    oprf_response: BabyJubJubPoint,
    beta_bits: [bool; 251],
) -> BabyJubJubPointInSubgroup {
    // We need to check that the response is in the prime order subgroup, otherwise the response may include a small-order component which may get canceled out during unblinding and allow malleability here.
    // Not checked here: `scalar_mul_bits` asserts the response is on the curve and in the subgroup.
    let response = BabyJubJubPointInSubgroup::from_point_unchecked(oprf_response);

    // Compute: oprf_response * beta === oprf_response_blinded
    // A multiple of a subgroup point is in the subgroup.
    response.scalar_mul_bits(beta_bits)
}

#[test]
fn verified_oprf_kat_test() {
    let beta = 2387462819376525223098422965806766751285565755980265072594901385662518965922;
    let oprf_pk = BabyJubJubPointInSubgroup::new(
        16048296497646113681290127133582586009660277510307938775951186660467382774945,
        13451097916688865791218925679662796109386737920791997438101375513111619197164,
    );
    let dlog_e = 5609293693019386176508931649877337091590878173635241438306548223920379307458;
    let dlog_s = 1167493435914595771361530871033173621661932035514996719837354510862251986174;
    let oprf_response = BabyJubJubPoint::new(
        11771927497930831763844779626723106344742708040976110136703486119568919340013,
        19299702061490581533153169629464406607119112637706400365988657399831357218309,
    );
    let client_input =
        16778459034791831994680912315190773394547154204120376000937183272785502542361;
    let ds_dlog = 1523098184080632582082867317389990410064981862;
    let ds_out = 1773399373884719043551596035141478;

    let expected_output =
        21342856517406476000190785734870568200315738457615815351702849709270076362125;

    let verified_output = verified_oprf(
        beta,
        oprf_pk,
        dlog_e,
        dlog_s,
        oprf_response,
        client_input,
        ds_dlog,
        ds_out,
    );
    assert(verified_output == expected_output, "Final output mismatch");
}

global KAT_BETA: Field =
    2387462819376525223098422965806766751285565755980265072594901385662518965922;

#[test(should_fail_with = "Point is not on the BabyJubJub curve")]
fn test_unblinding_rejects_off_curve_response() {
    let bits = BabyJubJubScalarFieldElement::new(KAT_BETA).to_le_bits();
    let _ = verify_unblinding_of_response(BabyJubJubPoint::new_unchecked(10, 2), bits);
}

#[test(should_fail_with = "Point is not in the correct subgroup")]
fn test_unblinding_rejects_order_eight_response() {
    let bits = BabyJubJubScalarFieldElement::new(KAT_BETA).to_le_bits();
    // [R]G8, a point of order 8.
    let t8 = BabyJubJubPoint::new(
        4342719913949491028786768530115087822524712248835451589697801404893164183326,
        4826523245007015323400664741523384119579596407052839571721035538011798951543,
    );
    let _ = verify_unblinding_of_response(t8, bits);
}

#[test(should_fail_with = "Point is not in the correct subgroup")]
fn test_unblinding_rejects_response_plus_torsion() {
    let bits = BabyJubJubScalarFieldElement::new(KAT_BETA).to_le_bits();
    let response = BabyJubJubPoint::new(
        11771927497930831763844779626723106344742708040976110136703486119568919340013,
        19299702061490581533153169629464406607119112637706400365988657399831357218309,
    );
    let t8 = BabyJubJubPoint::new(
        4342719913949491028786768530115087822524712248835451589697801404893164183326,
        4826523245007015323400664741523384119579596407052839571721035538011798951543,
    );
    let _ = verify_unblinding_of_response(response.add(t8), bits);
}
