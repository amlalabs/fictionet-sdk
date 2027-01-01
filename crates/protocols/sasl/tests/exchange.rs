//! Mechanisms over decoded octets.
use base64ct::{Base64, Encoding};
use fictionet_proto_sasl::{
    Action, Client, Credentials, Error, Limits, Mechanism, Server, Verifier,
};

fn credentials() -> Credentials {
    Credentials {
        username: "user".into(),
        authorization: String::new(),
        password: "pencil".into(),
    }
}
#[test]
fn published_scram_exchange_and_clone() {
    let m = Mechanism::ScramSha256;
    let limits = Limits::default();
    let mut c = Client::new(m, credentials(), "rOprNGfwEbeRWgbNEkqO".into(), limits);
    let first = c.respond(b"").unwrap();
    assert_eq!(first, b"n,,n=user,r=rOprNGfwEbeRWgbNEkqO");
    let (mut s, a) = Server::start(m, Some(&first), limits).unwrap();
    assert!(matches!(a,Action::Lookup{username,..} if username=="user"));
    let salt = Base64::decode_vec("W22ZaJ0SNY7soEsUEjb6gQ==").unwrap();
    let verifier = Verifier::derive("pencil", &salt, 4096).unwrap();
    let response = s
        .challenge(verifier, "%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0")
        .unwrap();
    assert_eq!(
        response,
        b"r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096"
    );
    let mut other = c.clone();
    let proof = c.respond(&response).unwrap();
    assert_eq!(other.respond(&response).unwrap(), proof);
    assert_eq!(proof,b"c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ=");
    let mut bad = proof.clone();
    bad[2] = b'a';
    assert!(s.clone().receive(&bad).is_err());
    let Action::Challenge(signature) = s.receive(&proof).unwrap() else {
        panic!()
    };
    assert_eq!(signature, b"v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4=");
    assert_eq!(other.respond(b"v=AAAA"), Err(Error::InvalidProof));
    assert!(!other.complete());
    assert!(matches!(
        s.receive(&c.respond(&signature).unwrap()),
        Ok(Action::Authenticated)
    ));
    assert!(c.complete());
}

#[test]
fn both_password_mechanisms_solicit_a_missing_initial_response() {
    for m in [Mechanism::Plain, Mechanism::Login] {
        let mut client = Client::new(m, credentials(), String::new(), Limits::default());
        let (mut server, mut action) = Server::start(m, None, Limits::default()).unwrap();
        while let Action::Challenge(b) = action {
            action = server.receive(&client.respond(&b).unwrap()).unwrap();
        }
        let Action::Verify(c) = action else { panic!() };
        assert_eq!(c.username, "user");
        assert_eq!(c.password, "pencil");
        assert!(client.complete());
    }
}
#[test]
fn invalid_inputs_do_not_finish_authentication() {
    for s in ["\0bob\0", "\0\0x", "auth\0bob\0p\0p"] {
        assert!(Server::start(Mechanism::Plain, Some(s.as_bytes()), Limits::default()).is_err());
    }
    for s in [
        "r=wrong,s=AA==,i=4096",
        "r=abc,s=AA==,i=1000001",
        "r=abc,s=AA==,i=4096,m=bad",
    ] {
        let mut c = Client::new(
            Mechanism::ScramSha256,
            credentials(),
            "ab".into(),
            Limits::default(),
        );
        c.respond(b"").unwrap();
        assert!(c.respond(s.as_bytes()).is_err());
        assert!(!c.complete());
    }
}
