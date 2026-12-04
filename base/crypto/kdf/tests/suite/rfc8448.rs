//! The TLS 1.3 key schedule in `fictionet-kdf` against every trace in RFC 8448
//! (sections 3 through 7), with label, expansion, domain separation and nonce
//! bounds over SHA-256 and SHA-384.

use fictionet_kdf::{
    IncrementalHash, Refused, expand_label, hkdf_expand,
    tls13::{
        ScheduleLabel, derive_secret, derived_salt, early_secret, exporter, finished_key,
        handshake_secret, master_secret, next_traffic_secret, schedule_secret, traffic_iv,
        traffic_key, verify_data,
    },
    xor_nonce,
};
use sha2::Digest;

struct Sha256;

impl IncrementalHash for Sha256 {
    const OUT: usize = 32;
    const BLOCK: usize = 64;
    type State = sha2::Sha256;

    fn start() -> Self::State {
        sha2::Sha256::new()
    }

    fn update(state: &mut Self::State, data: &[u8]) {
        state.update(data);
    }

    fn finish(state: Self::State, out: &mut [u8]) {
        out.copy_from_slice(&state.finalize());
    }
}

struct Sha384;

impl IncrementalHash for Sha384 {
    const OUT: usize = 48;
    const BLOCK: usize = 128;
    type State = sha2::Sha384;

    fn start() -> Self::State {
        sha2::Sha384::new()
    }

    fn update(state: &mut Self::State, data: &[u8]) {
        state.update(data);
    }

    fn finish(state: Self::State, out: &mut [u8]) {
        out.copy_from_slice(&state.finalize());
    }
}

fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text
        .bytes()
        .filter(|b| !b.is_ascii_whitespace())
        .map(|b| match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => panic!("invalid hex digit"),
        })
        .collect();
    assert_eq!(digits.len() % 2, 0);
    digits
        .as_chunks::<2>()
        .0
        .iter()
        .map(|[hi, lo]| hi * 16 + lo)
        .collect()
}

/// Every key-schedule input and output of one RFC 8448 handshake trace.
struct Trace {
    psk: Option<&'static str>,
    shared: &'static str,
    transcript_ch_sh: &'static str,
    transcript_before_sfin: &'static str,
    transcript_through_sfin: &'static str,
    transcript_before_cfin: &'static str,
    transcript_through_cfin: &'static str,
    early_secret: &'static str,
    handshake_salt: &'static str,
    handshake_secret: &'static str,
    client_handshake: &'static str,
    server_handshake: &'static str,
    master_salt: &'static str,
    master_secret: &'static str,
    server_handshake_key: &'static str,
    server_handshake_iv: &'static str,
    server_finished_key: &'static str,
    server_verify_data: &'static str,
    client_application: &'static str,
    server_application: &'static str,
    exporter_master: &'static str,
    server_application_key: &'static str,
    server_application_iv: &'static str,
    client_handshake_key: &'static str,
    client_handshake_iv: &'static str,
    client_finished_key: &'static str,
    client_verify_data: &'static str,
    client_application_key: &'static str,
    client_application_iv: &'static str,
    resumption_master: &'static str,
}

fn check_traffic_keys(secret: &[u8], expected_key: &str, expected_iv: &str) {
    let mut key = [0; 16];
    let mut iv = [0; 12];
    traffic_key::<Sha256>(secret, &mut key).unwrap();
    traffic_iv::<Sha256>(secret, &mut iv).unwrap();
    assert_eq!(key.as_slice(), hex(expected_key));
    assert_eq!(iv.as_slice(), hex(expected_iv));
}

fn check_finished(base_key: &[u8], transcript: &str, expected_key: &str, expected_verify: &str) {
    let mut key = [0; 32];
    finished_key::<Sha256>(base_key, &mut key).unwrap();
    assert_eq!(key.as_slice(), hex(expected_key));
    let mut verify = [0; 32];
    verify_data::<Sha256>(base_key, &hex(transcript), &mut verify).unwrap();
    assert_eq!(verify.as_slice(), hex(expected_verify));
}

fn check_schedule(
    secret: &[u8],
    label: ScheduleLabel,
    transcript: &str,
    expected: &str,
) -> [u8; 32] {
    let mut out = [0; 32];
    schedule_secret::<Sha256>(secret, label, &hex(transcript), &mut out).unwrap();
    assert_eq!(out.as_slice(), hex(expected));
    out
}

fn check_handshake_stage(trace: &Trace) -> [u8; 32] {
    let psk = trace.psk.map(hex);
    let mut early = [0; 32];
    early_secret::<Sha256>(psk.as_deref(), &mut early);
    assert_eq!(early.as_slice(), hex(trace.early_secret));

    let mut hs_salt = [0; 32];
    derived_salt::<Sha256>(&early, &mut hs_salt).unwrap();
    assert_eq!(hs_salt.as_slice(), hex(trace.handshake_salt));

    let mut handshake = [0; 32];
    handshake_secret::<Sha256>(&early, Some(&hex(trace.shared)), &mut handshake).unwrap();
    assert_eq!(handshake.as_slice(), hex(trace.handshake_secret));

    let client_hs = check_schedule(
        &handshake,
        ScheduleLabel::ClientHandshakeTraffic,
        trace.transcript_ch_sh,
        trace.client_handshake,
    );
    let server_hs = check_schedule(
        &handshake,
        ScheduleLabel::ServerHandshakeTraffic,
        trace.transcript_ch_sh,
        trace.server_handshake,
    );
    check_traffic_keys(
        &server_hs,
        trace.server_handshake_key,
        trace.server_handshake_iv,
    );
    check_traffic_keys(
        &client_hs,
        trace.client_handshake_key,
        trace.client_handshake_iv,
    );
    check_finished(
        &server_hs,
        trace.transcript_before_sfin,
        trace.server_finished_key,
        trace.server_verify_data,
    );
    check_finished(
        &client_hs,
        trace.transcript_before_cfin,
        trace.client_finished_key,
        trace.client_verify_data,
    );
    handshake
}

fn check_trace(trace: &Trace) {
    let handshake = check_handshake_stage(trace);

    let mut ms_salt = [0; 32];
    derived_salt::<Sha256>(&handshake, &mut ms_salt).unwrap();
    assert_eq!(ms_salt.as_slice(), hex(trace.master_salt));

    let mut master = [0; 32];
    master_secret::<Sha256>(&handshake, &mut master).unwrap();
    assert_eq!(master.as_slice(), hex(trace.master_secret));

    let client_app = check_schedule(
        &master,
        ScheduleLabel::ClientApplicationTraffic,
        trace.transcript_through_sfin,
        trace.client_application,
    );
    let server_app = check_schedule(
        &master,
        ScheduleLabel::ServerApplicationTraffic,
        trace.transcript_through_sfin,
        trace.server_application,
    );
    check_schedule(
        &master,
        ScheduleLabel::ExporterMaster,
        trace.transcript_through_sfin,
        trace.exporter_master,
    );
    check_traffic_keys(
        &server_app,
        trace.server_application_key,
        trace.server_application_iv,
    );
    check_traffic_keys(
        &client_app,
        trace.client_application_key,
        trace.client_application_iv,
    );
    check_schedule(
        &master,
        ScheduleLabel::ResumptionMaster,
        trace.transcript_through_cfin,
        trace.resumption_master,
    );
}

// RFC 8448 section 3: Simple 1-RTT Handshake, plus ticket PSK derivation.
#[test]
fn rfc8448_section_3_simple_handshake() {
    let trace = Trace {
        psk: None,
        shared: "8bd4054fb55b9d63fdfbacf9f04b9f0d35e6d63f537563efd46272900f89492d",
        transcript_ch_sh: "860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8",
        transcript_before_sfin: "edb7725fa7a3473b031ec8ef65a2485493900138a2b91291407d7951a06110ed",
        transcript_through_sfin: "9608102a0f1ccc6db6250b7b7e417b1a000eaada3daae4777a7686c9ff83df13",
        transcript_before_cfin: "9608102a0f1ccc6db6250b7b7e417b1a000eaada3daae4777a7686c9ff83df13",
        transcript_through_cfin: "209145a96ee8e2a122ff810047cc952684658d6049e86429426db87c54ad143d",
        early_secret: "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a",
        handshake_salt: "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba",
        handshake_secret: "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac",
        client_handshake: "b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21",
        server_handshake: "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38",
        master_salt: "43de77e0c77713859a944db9db2590b53190a65b3ee2e4f12dd7a0bb7ce254b4",
        master_secret: "18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919",
        server_handshake_key: "3fce516009c21727d0f2e4e86ee403bc",
        server_handshake_iv: "5d313eb2671276ee13000b30",
        server_finished_key: "008d3b66f816ea559f96b537e885c31fc068bf492c652f01f288a1d8cdc19fc8",
        server_verify_data: "9b9b141d906337fbd2cbdce71df4deda4ab42c309572cb7fffee5454b78f0718",
        client_application: "9e40646ce79a7f9dc05af8889bce6552875afa0b06df0087f792ebb7c17504a5",
        server_application: "a11af9f05531f856ad47116b45a950328204b4f44bfb6b3a4b4f1f3fcb631643",
        exporter_master: "fe22f881176eda18eb8f44529e6792c50c9a3f89452f68d8ae311b4309d3cf50",
        server_application_key: "9f02283b6c9c07efc26bb9f2ac92e356",
        server_application_iv: "cf782b88dd83549aadf1e984",
        client_handshake_key: "dbfaa693d1762c5b666af5d950258d01",
        client_handshake_iv: "5bd3c71b836e0b76bb73265f",
        client_finished_key: "b80ad01015fb2f0bd65ff7d4da5d6bf83f84821d1f87fdc7d3c75b5a7b42d9c4",
        client_verify_data: "a8ec436d677634ae525ac1fcebe11a039ec17694fac6e98527b642f2edd5ce61",
        client_application_key: "17422dda596ed5d9acd890e3c63f5051",
        client_application_iv: "5b78923dee08579033e523d9",
        resumption_master: "7df235f2031d2a051287d02b0241b0bfdaf86cc856231f2d5aba46c434ec196c",
    };
    check_trace(&trace);
    // RFC 8446 section 4.6.1: ticket PSK from resumption_master_secret and nonce 0x0000.
    let mut ticket = [0; 32];
    expand_label::<Sha256>(
        &hex(trace.resumption_master),
        b"resumption",
        &[0x00, 0x00],
        &mut ticket,
    )
    .unwrap();
    assert_eq!(
        ticket.as_slice(),
        hex("4ecd0eb6ec3b4d87f5d6028f922ca4c5851a277fd41311c9e62d2c9492e1c4f3")
    );
}

// RFC 8448 section 4: Resumed 0-RTT Handshake, including binder and early data keys.
#[test]
fn rfc8448_section_4_resumed_handshake() {
    let psk = "4ecd0eb6ec3b4d87f5d6028f922ca4c5851a277fd41311c9e62d2c9492e1c4f3";
    let trace = Trace {
        psk: Some(psk),
        shared: "f44194756ff9ec9d25180635d66ea6824c6ab3bf179977be37f723570e7ccb2e",
        transcript_ch_sh: "f736cb34fe25e701551bee6fd24c1cc7102a7daf9405cb15d97aafe16f757d03",
        transcript_before_sfin: "04055455ef74b2322ba366cbc4cfe02723434b37b9b3671bb5a3006056d8f02f",
        transcript_through_sfin: "b0aeffc46a2cfe33114e6fd7d51f9f04b1ca3c497dab08934a774a9d9ad7dbf3",
        transcript_before_cfin: "9f23a00c1f08fc18807b8b68237b565df20d4c50dd8e49ef612e1a5bb16c5867",
        transcript_through_cfin: "c3c122e0bd907a4a3ff6112d8fd53dbf89c773d9552e8b6b9d56d361b3a97bf6",
        early_secret: "9b2188e9b2fc6d64d71dc329900e20bb41915000f678aa839cbb797cb7d8332c",
        handshake_salt: "5f1790bbd82c5e7d376ed2e1e52f8e6038c9346db61b43be9a52f77ef3998e80",
        handshake_secret: "005cb112fd8eb4ccc623bb88a07c64b3ede1605363fc7d0df8c7ce4ff0fb4ae6",
        client_handshake: "2faac08f851d35fea3604fcb4de82dc62c9b164a70974d0462e27f1ab278700f",
        server_handshake: "fe927ae271312e8bf0275b581c54eef020450dc4ecffaa05a1a35d27518e7803",
        master_salt: "e2f16030251df0874ba19b9aba257610bc6d531c1dd206df0ca6e84ae2a26742",
        master_secret: "e2d32d4ed66dd37897a0e80c84107503ce58bf8aad4cb55a5002d77ecb890ece",
        server_handshake_key: "27c6bdc0a3dcea39a47326d79bc9e4ee",
        server_handshake_iv: "9569ecdd4d0536705e9ef725",
        server_finished_key: "4bb74cae7a5dc8914604c0bfbe2f0c062396883922bec8a15e2a9b532a5d392c",
        server_verify_data: "48d3e0e1b3d907c6acff145e16090388c77b05c050b634ab1a88bbd0dd1a34b2",
        client_application: "2abbf2b8e381d23dbebe1dd2a7d16a8bf484cb4950d23fb7fb7fa8547062d9a1",
        server_application: "cc21f1bf8feb7dd5fa505bd9c4b468a9984d554a993dc49e6d285598fb672691",
        exporter_master: "3fd93d4ffddc98e64b14dd107aedf8ee4add23f4510f58a4592d0b201bee56b4",
        server_application_key: "e857c690a34c5a9129d833619684f95e",
        server_application_iv: "0685d6b561aab9ef1013faf9",
        client_handshake_key: "b1530806f4adfeac83f1413032bbfa82",
        client_handshake_iv: "eb50c16be7654abf99dd06d9",
        client_finished_key: "5ace394c26980d581243f627d1150ae27e37fa52364e0a7f20ac686d09cd0e8e",
        client_verify_data: "7230a9c952c25cd6138fc5e6628308c41c5335dd81b9f96bcea50fd32bda416d",
        client_application_key: "3cf122f301c6358ca7989553250efd72",
        client_application_iv: "ab1aec26aa78b8fc1176b9ac",
        resumption_master: "5e95bdf1f89005ea2e9aa0ba85e728e3c19c5fe0c699e3f5bee59faebd0b5406",
    };
    check_trace(&trace);
    // Early binder, client early traffic secret, early exporter, and 0-RTT write keys.
    let early = hex(trace.early_secret);
    let empty_hash = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    let binder = check_schedule(
        &early,
        ScheduleLabel::ResBinder,
        empty_hash,
        "69fe131a3bbad5d63c64eebcc30e395b9d8107726a13d074e389dbc8a4e47256",
    );
    check_finished(
        &binder,
        "63224b2e4573f2d3454ca84b9d009a04f6be9e05711a8396473aefa01e924a14",
        "5588673e72cb59c87d220caffe94f2dea9a3b1609f7d50e90a48227db9ed7eaa",
        "3add4fb2d8fdf822a0ca3cf7678ef5e88dae990141c5924d57bb6fa31b9e5f9d",
    );
    let ch_hash = "08ad0fa05d7c7233b1775ba2ff9f4c5b8b59276b7f227f13a976245f5d960913";
    let client_early = check_schedule(
        &early,
        ScheduleLabel::ClientEarlyTraffic,
        ch_hash,
        "3fbbe6a60deb66c30a32795aba0eff7eaa10105586e7be5c09678d63b6caab62",
    );
    check_schedule(
        &early,
        ScheduleLabel::EarlyExporter,
        ch_hash,
        "b2026866610937d7423e5be90862ccf24c0e6091186d34f812089ff5be2ef7df",
    );
    check_traffic_keys(
        &client_early,
        "920205a5b7bf2115e6fc5c2942834f54",
        "6d475f0993c8e564610db2b9",
    );
}

// RFC 8448 section 5: HelloRetryRequest.
#[test]
fn rfc8448_section_5_hello_retry_request() {
    check_trace(&Trace {
        psk: None,
        shared: "c142ce13ca11b5c2233652e63ad3d97844f1621fbfb9de69d547dc8fedeabeb4",
        transcript_ch_sh: "8aa8e828ec2f8a884fec95a3139de01c15a3daa7ff5bfc3f4bfcc21b438d7bf8",
        transcript_before_sfin: "5614a09dfce10c45e7a58394bd6dabbefaa1d838e7f4b74966fada310ef2e77b",
        transcript_through_sfin: "50f63cbf36b0dd049e7a0ba27d6455745ea2aaac54bb167f9950b2b7ce9509da",
        transcript_before_cfin: "50f63cbf36b0dd049e7a0ba27d6455745ea2aaac54bb167f9950b2b7ce9509da",
        transcript_through_cfin: "0e8b349158b855fdcd0c11dbbc4e83e43caa6e483c6c65df53151888e50165f4",
        early_secret: "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a",
        handshake_salt: "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba",
        handshake_secret: "ce022e5e6e81e50736d773f2d3adfce8220d049bf510f0dbfac927ef4243b148",
        client_handshake: "158aa7ab8855073582b41d674b4055cabcc534728f659314861b4e08e2011566",
        server_handshake: "3403e781e2af7b6508da28574f6e95a1abf162de83a97927c37672a4a0cef8a1",
        master_salt: "ad1cbcd3a0dc7053eeb3ed3a47901d16a9fc63a73c64beb567481a7dfb3a2cb3",
        master_secret: "1131545d0baf79ddce9b87f06945781a57dd18ef378dcd2060f8f9a569027ed8",
        server_handshake_key: "4646bfac1712c426cd78d8a24a8a6f6b",
        server_handshake_iv: "c7d395c08d62f297d13768ea",
        server_finished_key: "e7f8bb3ea4b6c30c4710b3d09c3313658117e70b097e850368e2510ca5631f74",
        server_verify_data: "8863e6bfb0420a927fa27f34336a70ae426e968e3eb884945b96856dba3976d1",
        client_application: "75ecf4b972525aa0dcd057c9944d4cd5d82671d8843141d7dc2a4ff15a21dc51",
        server_application: "5c74f87df04225db0f8209c9de6429e49435fdefa7cad61864874d12f31cfc8d",
        exporter_master: "7c06d3ae106a3a374ace4837b3985cac67780a6e2c5c04b58319d584df09d223",
        server_application_key: "f27a5d97bd25550c4823b0f3e5d29388",
        server_application_iv: "0dd631f7b71cbbc797c35fe7",
        client_handshake_key: "2f1f918663d590e7421149a29d94b0b6",
        client_handshake_iv: "414d5485235e1a688793bd74",
        client_finished_key: "81be4131fbb9b6f4471450846f74fd1e68c5224ba7c2a8677f5c53ad226fdc13",
        client_verify_data: "23f52fdb0709a55bd7f79b991f25484087bcfd4d4380b12326a52a28b2e368e1",
        client_application_key: "a7eb2a0525eb4331d58fcbf9f7ca2e9c",
        client_application_iv: "86e8be227c1bd2b3e39cb444",
        resumption_master: "09170c6d472721566f9cf99b08699daff561ec8fb22d5a32c3f94ce009b69975",
    });
}

// RFC 8448 section 6: Client Authentication.
#[test]
fn rfc8448_section_6_client_authentication() {
    check_trace(&Trace {
        psk: None,
        shared: "7dc114f6475dfa7977be736ef7cbebc48c70329e8e9a74b4d7033c43f9597d4f",
        transcript_ch_sh: "88ebc042bd0d5a643b22fca7a47defd4007dfe184949a6261c596c4e002a74a2",
        transcript_before_sfin: "ab7bb7151312882a263c45d29e2cfb389a64ff781e227d5e5b58976653837d63",
        transcript_through_sfin: "5177a29af5a17f9b4933e431851d128345366c1720d38f8f0465eeeae6740372",
        transcript_before_cfin: "c201e184ef389b8239f5d2e374fc2a69bd8d279667ad3f889bfaa665315eab9f",
        transcript_through_cfin: "391d004bd84c831b1582444414b4dc8064010ecc76f37f88bfeb1e88fe135c25",
        early_secret: "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a",
        handshake_salt: "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba",
        handshake_secret: "d995243674fb6400d7d37bc0e9861bdbd9ed095601dcf2994874f2803de22e39",
        client_handshake: "cec7a30c6872070f22a7eeb065768db67c45e29533db879908ce6dc66f5911de",
        server_handshake: "8b02d3c00442a2722c4098ebe8675b23e801510f0d7ed778d8eb0b8f42a19a5e",
        master_salt: "74575526b07c81a9c1b17e6b34e0e6d084747a61f396f597ebb92c0736ec60e8",
        master_secret: "57c15d7b9d441b3d40a9c6ea8a3d730e07b3a1ea7a3339ed7070b9a74a3f4f28",
        server_handshake_key: "6cb6e60619d8c7355c5d4c4bc2be90d5",
        server_handshake_iv: "64f239530c3b888fde85e0be",
        server_finished_key: "4e795cde239d5e190eae441b9e716eeb138549058cdb76fa9aeeaf548aef563e",
        server_verify_data: "93b70cdf4781985b96345caac701b4e750d3042df1a689d8faca812251113c11",
        client_application: "73c2e890fa8d067258d6d50fa92fe456b098cf00d9727eed91e8892ef4e6f860",
        server_application: "c49a91faf57f8c545d5048a015bf849ff63942e4a7edcd319f8b438a97c52e21",
        exporter_master: "052e39795e5f2be6e4e0974cfdd86c6a7afe3e57e5589810a3cccf642958beb2",
        server_application_key: "88b3123ddecadf8c1ba298e2c18176b0",
        server_application_iv: "4e0978513f9de8327c08e4f3",
        client_handshake_key: "916948f728d9823fa41a004d083f217f",
        client_handshake_iv: "64153d79bac9ea10ca5a0a88",
        client_finished_key: "4fddd76bbcb8e30c7261b1db401bb136ed39bce6a4815a2124476e27e6cbcbf6",
        client_verify_data: "9afe2ba2f63a09d229d8a429e5b37ffd9fcc73bdb5911b82425972aa2892440f",
        client_application_key: "cdc09c806aa8f86dfcd51efc44a0c039",
        client_application_iv: "6ef852e78b46d913668e53e7",
        resumption_master: "1006dccbf40eb4eb978bff0392a9e452a4fbad58aa14784d5a241c6b49daccfb",
    });
}

// RFC 8448 section 7: Middlebox Compatibility Mode.
#[test]
fn rfc8448_section_7_compatibility_mode() {
    check_trace(&Trace {
        psk: None,
        shared: "eef790559077db5bb63b6684e4169f051e8fb34ce59bafce2f9c8ee68cc4eb79",
        transcript_ch_sh: "745c55bac399310b7b5a7c81a2c130b4d56dff6f68c3ab477857601e01f1f8d1",
        transcript_before_sfin: "84f6da398addc92323375433a00768c17c85d4d118931aa57aceb1aa18a1a61f",
        transcript_through_sfin: "0707dcac7b2fa428cc7f691694a2590c806aaa5c0cf5087ed5385012e7f96cd4",
        transcript_before_cfin: "0707dcac7b2fa428cc7f691694a2590c806aaa5c0cf5087ed5385012e7f96cd4",
        transcript_through_cfin: "a021d3a05bd418a772813875ef79b0af68c5123215427ab7333f8c27722a9fd5",
        early_secret: "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a",
        handshake_salt: "6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba",
        handshake_secret: "f91761354a67e9b07c6dcc3a55707efa69c4519d8040e5f215121e0df69afa4a",
        client_handshake: "2c3cb24a1081edb59518ee6861e89a6b72b3801afe7713e4cbbc21c0795bf831",
        server_handshake: "cace3d555cc1c577cf970cff28cf978d6a9800085442e18d695b50f3151d18c8",
        master_salt: "5da12dc47835ba73fdd994b14ab7e63cc63f0d79162f6756e9a46756c8b2b642",
        master_secret: "628112dae2f702488063e42de6c850a5c0820b90903e00abc31875da03d4bc5b",
        server_handshake_key: "041091fdab29f2c8abfb156dc5fc8d54",
        server_handshake_iv: "7464d791685de05998fcbadb",
        server_finished_key: "2c9f72f27b81e7df668caccd49371f1286d411e16c8ccc1c0d9aed72cbbdc080",
        server_verify_data: "c8c3a8f1bff5274061f4bc3a7caffbdc9616094ca625caa65f8e76ed46db74d3",
        client_application: "743e4c6b56cf3909d1b06d01956ccd2c4b37758449aec41d98dae44924eaa299",
        server_application: "b6b8144aa335ed3059c0c9c8f0ecabf7afc94af6643bdecdfd9210188fab7451",
        exporter_master: "fb69121cea334db459e12272d179baca2369b643d11a6ac72b8b27a5c964feb1",
        server_application_key: "edc4cbd0041c28cc7167441d7ca53e6a",
        server_application_iv: "bf6c7d8e0a9545b427dcf139",
        client_handshake_key: "62d13c13ffd7402fc1c09e3d163665cb",
        client_handshake_iv: "7166f20028bf146dcfbd5a40",
        client_finished_key: "77341abc8c0ffab5180736713e41d2f665c410a404c8c21edcd948a4440fd80c",
        client_verify_data: "692cab155cc6c100ead60733d0617f6fb09b71aa1e8c9accbbbc9e8ed336c1dd",
        client_application_key: "33d7f9709756c966488ad4438437e673",
        client_application_iv: "c5f30d34b0e91b7d6c8eea65",
        resumption_master: "0b5d4407cea0a42a3a81dd477647b7fe9180db297e5114f1ad8796b4dc475004",
    });
}

fn label_bounds<H: IncrementalHash>() {
    let secret = vec![0; H::OUT];
    let mut small = [0; 1];
    let mut digest = vec![0; H::OUT];
    for length in [0, 250, 255] {
        let label = vec![b'x'; length];
        assert_eq!(
            expand_label::<H>(&secret, &label, &[], &mut small),
            Err(Refused)
        );
        assert_eq!(
            derive_secret::<H>(&secret, &label, &secret, &mut digest),
            Err(Refused)
        );
        assert_eq!(
            exporter::<H>(&secret, &label, &[], &mut small),
            Err(Refused)
        );
    }
    for length in [256, 300] {
        assert_eq!(
            expand_label::<H>(&secret, b"key", &vec![0; length], &mut small),
            Err(Refused)
        );
    }
    let mut maximum = vec![0; H::OUT * 255];
    expand_label::<H>(&secret, &[b'x'; 249], &[0; 255], &mut maximum).unwrap();
    assert_eq!(
        expand_label::<H>(&secret, b"key", &[], &mut vec![0; H::OUT * 255 + 1]),
        Err(Refused)
    );
    assert_eq!(
        exporter::<H>(&secret, b"label", &[], &mut vec![0; H::OUT * 255 + 1]),
        Err(Refused)
    );
    assert_eq!(
        expand_label::<H>(&secret, b"key", &[], &mut vec![0; 65536]),
        Err(Refused)
    );
    assert_eq!(
        hkdf_expand::<H>(&secret, &[], &mut vec![0; H::OUT * 255 + 1]),
        Err(Refused)
    );
    expand_label::<H>(&secret, b"key", &[], &mut []).unwrap();
    assert_eq!(
        derive_secret::<H>(&secret, b"derived", &secret, &mut vec![0; H::OUT - 1]),
        Err(Refused)
    );
    assert_eq!(
        next_traffic_secret::<H>(&secret, &mut vec![0; H::OUT - 1]),
        Err(Refused)
    );
    assert_eq!(
        finished_key::<H>(&secret, &mut vec![0; H::OUT - 1]),
        Err(Refused)
    );
    assert_eq!(
        verify_data::<H>(&secret, &secret, &mut vec![0; H::OUT - 1]),
        Err(Refused)
    );
}

fn schedule_domains<H: IncrementalHash>() {
    for seed in [0u8, 1, 42, 255] {
        let secret = vec![seed; H::OUT];
        let mut early = vec![0; H::OUT];
        early_secret::<H>(Some(&secret), &mut early);
        let mut ext_binder = vec![0; H::OUT];
        let mut res_binder = vec![0; H::OUT];
        schedule_secret::<H>(&early, ScheduleLabel::ExtBinder, &secret, &mut ext_binder).unwrap();
        schedule_secret::<H>(&early, ScheduleLabel::ResBinder, &secret, &mut res_binder).unwrap();
        assert_ne!(ext_binder, res_binder);

        let mut handshake = vec![0; H::OUT];
        handshake_secret::<H>(&early, Some(&secret), &mut handshake).unwrap();
        let mut chs = vec![0; H::OUT];
        let mut shs = vec![0; H::OUT];
        schedule_secret::<H>(
            &handshake,
            ScheduleLabel::ClientHandshakeTraffic,
            &secret,
            &mut chs,
        )
        .unwrap();
        schedule_secret::<H>(
            &handshake,
            ScheduleLabel::ServerHandshakeTraffic,
            &secret,
            &mut shs,
        )
        .unwrap();
        assert_ne!(chs, shs);

        let mut master = vec![0; H::OUT];
        master_secret::<H>(&handshake, &mut master).unwrap();
        let mut cap = vec![0; H::OUT];
        let mut sap = vec![0; H::OUT];
        schedule_secret::<H>(
            &master,
            ScheduleLabel::ClientApplicationTraffic,
            &secret,
            &mut cap,
        )
        .unwrap();
        schedule_secret::<H>(
            &master,
            ScheduleLabel::ServerApplicationTraffic,
            &secret,
            &mut sap,
        )
        .unwrap();
        assert_ne!(cap, sap);

        let mut updated = vec![0; H::OUT];
        let mut twice = vec![0; H::OUT];
        next_traffic_secret::<H>(&cap, &mut updated).unwrap();
        next_traffic_secret::<H>(&updated, &mut twice).unwrap();
        assert_ne!(updated, cap);
        assert_ne!(twice, updated);

        let mut first = [0; 32];
        let mut second = [0; 32];
        exporter::<H>(&secret, b"label", b"context", &mut first).unwrap();
        exporter::<H>(&secret, b"label", b"changed", &mut second).unwrap();
        assert_ne!(first, second);
        exporter::<H>(&secret, b"other", b"context", &mut second).unwrap();
        assert_ne!(first, second);
    }
}

#[test]
fn both_hashes_enforce_label_and_expansion_bounds() {
    label_bounds::<Sha256>();
    label_bounds::<Sha384>();
    assert_eq!(
        traffic_key::<Sha256>(&[0; 32], &mut vec![0; 8161]),
        Err(Refused)
    );
    assert_eq!(
        traffic_key::<Sha384>(&[0; 48], &mut vec![0; 12241]),
        Err(Refused)
    );
}

#[test]
fn schedule_domains_preserve_key_separation() {
    schedule_domains::<Sha256>();
    schedule_domains::<Sha384>();
}

#[test]
fn record_nonces_preserve_the_prefix_and_recover_the_iv() {
    for seed in 0..=u8::MAX {
        let iv = [seed; 12];
        for sequence in [0, 1, 255, 256, u64::from(u32::MAX), u64::MAX - 1, u64::MAX] {
            let mut nonce = [0; 12];
            xor_nonce(&iv, sequence, &mut nonce);
            assert_eq!(nonce[..4], iv[..4]);
            let mut recovered = [0; 12];
            xor_nonce(&nonce, sequence, &mut recovered);
            assert_eq!(recovered, iv);
            if sequence != 0 {
                assert_ne!(nonce, iv);
            }
        }
    }
}
