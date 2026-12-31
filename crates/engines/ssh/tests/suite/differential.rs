//! Typed protocol scenarios; cryptography and packet decoding use the unit test stand-ins.

use crate::support;

use support::*;

/// RFC 4253 section 4.2: identification precedes binary transport.
#[test]
fn identification_is_emitted_before_key_exchange() {
    let mut e = engine();
    accepted(&mut e, Command::Identify);
    assert!(matches!(
        e.give_below(),
        Some(TransportOutput::Identification(_))
    ));
    assert!(matches!(
        e.take_above(e.now(), Command::Identify),
        Err(TakeError::Disabled)
    ));
}

/// RFC 4253 section 4.2: preamble lines must not masquerade as identification.
#[test]
fn preamble_cannot_contain_an_identification_or_line_break() {
    let mut e = engine();
    for text in [b"SSH-2.0-other".as_slice(), b"hello\r", b"hello\n"] {
        assert!(matches!(
            e.take_above(e.now(), Command::Preamble { text: b(text) }),
            Err(TakeError::Refused)
        ));
    }
    accepted(
        &mut e,
        Command::Preamble {
            text: b(b"welcome"),
        },
    );
    accepted(&mut e, Command::Identify);
    assert!(matches!(e.give_below(), Some(TransportOutput::Preamble(_))));
    assert!(matches!(
        e.give_below(),
        Some(TransportOutput::Identification(_))
    ));
}

/// RFC 4253 section 11.1: the adapter reports an unsupported protocol version.
#[test]
fn unsupported_version_disconnect_reason() {
    let mut e = identified();
    assert!(e.take_below(e.now(), Below::InvalidIdentification).is_ok());
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Disconnect { reason: 8, .. }))
    );
    assert!(e.is_closed());
}

/// RFC 4253 section 7.1: every algorithm category needs a common choice.
#[test]
fn missing_algorithm_in_each_category_disconnects() {
    for category in 0..8 {
        let mut e = identified();
        let mut k = offer();
        let lists = [
            &mut k.kex,
            &mut k.host_key,
            &mut k.enc_c2s,
            &mut k.enc_s2c,
            &mut k.mac_c2s,
            &mut k.mac_s2c,
            &mut k.comp_c2s,
            &mut k.comp_s2c,
        ];
        *lists.into_iter().nth(category).unwrap() = bs(&[b"unknown@example.org"]);
        receive(&mut e, Msg::Kexinit(Box::new(k)));
        assert!(
            messages(&mut e)
                .iter()
                .any(|m| matches!(m, Msg::Disconnect { reason: 3, .. }))
        );
        assert!(e.is_closed());
    }
}

/// RFC 4253 section 7.1: differing client preferences still negotiate common algorithms.
#[test]
fn client_preferences_can_differ_from_server_preferences() {
    let s = server();
    let group = s.world.group.clone();
    let mut e = s.identified();
    let mut k = offer();
    k.kex.reverse();
    k.host_key.reverse();
    k.enc_c2s.reverse();
    k.mac_s2c.reverse();
    let out = exchange(&mut e, k);
    assert_eq!(group.get(), Some(Group::One));
    assert!(out.iter().any(
        |o| matches!(o, TransportOutput::Packet(p) if matches!(p.message, Msg::KexdhReply { .. }))
    ));
}

/// russh src/negotiation.rs:tests::wrong_guess_for_unknown_kex_is_ignored; RFC 4253 section 7.1.
#[test]
fn wrong_guess_discards_exactly_one_packet() {
    let mut e = identified();
    let mut k = offer();
    k.kex.insert(0, b(b"unknown@example.org"));
    k.first_kex_follows = true;
    receive(&mut e, Msg::Kexinit(Box::new(k)));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: 0 });
    assert!(messages(&mut e).is_empty());
    assert!(!e.is_closed());
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::KexdhReply { .. }))
    );
}

/// RFC 4253 sections 7 and 7.1: a host key preference mismatch also invalidates a guess.
#[test]
fn wrong_host_key_guess_is_discarded() {
    let mut e = identified();
    let mut k = offer();
    k.host_key.reverse();
    k.first_kex_follows = true;
    receive(&mut e, Msg::Kexinit(Box::new(k)));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: 0 });
    assert!(!e.is_closed());
    assert!(messages(&mut e).is_empty());
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::KexdhReply { .. }))
    );
}

/// russh src/negotiation.rs:tests::correct_guess_is_not_ignored; RFC 4253 section 7.1.
#[test]
fn correct_guess_is_processed() {
    let mut e = identified();
    let mut k = offer();
    k.first_kex_follows = true;
    receive(&mut e, Msg::Kexinit(Box::new(k)));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::KexdhReply { .. }))
    );
}

/// RFC 4253 section 7.1: no guessed packet is discarded when the flag is false.
#[test]
fn differing_preferences_without_guess_process_first_packet() {
    let mut e = identified();
    let mut k = offer();
    k.kex.reverse();
    receive(&mut e, Msg::Kexinit(Box::new(k)));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::KexdhReply { .. }))
    );
}

/// RFC 4253 sections 7.3 and 9: NEWKEYS uses old keys, subsequent packets use new keys.
#[test]
fn newkeys_switches_each_direction_separately() {
    let mut e = identified();
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    assert!(
        flush(&mut e)
            .iter()
            .any(|o| matches!(o, TransportOutput::Packet(p)
        if matches!(p.message, Msg::Newkeys) && p.epoch == 0 && p.material.is_none()))
    );
    assert_eq!(e.send_epoch(), 1);
    assert_eq!(e.receive_epoch(), 0);
    receive(&mut e, Msg::Newkeys);
    assert_eq!(e.receive_epoch(), 1);
    accepted(&mut e, Command::SendGeneric(Msg::Ignore { data: b(b"") }));
    assert!(
        flush(&mut e)
            .iter()
            .any(|o| matches!(o, TransportOutput::Packet(p)
        if p.epoch == 1 && p.material.is_some()))
    );
}

/// russh src/tests.rs:rekey_under_load::client_traffic_in_flight_during_server_rekey_survives; RFC 4253 section 7.1.
#[test]
fn in_flight_service_data_survives_local_rekey() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(&mut e, Command::Rekey);
    messages(&mut e);
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(b"data"),
        },
    );
    assert_eq!(e.channels().get(id as usize).unwrap().receive_window, 60);
    exchange(&mut e, offer());
    accepted(&mut e, Command::Read { id, bytes: 4 });
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Data { .. }))
    );
}

/// OpenSSH regress/rekey.sh; RFC 4253 sections 7.1 and 9: queue service traffic until our NEWKEYS is sent.
#[test]
fn rekey_blocks_service_output_then_resumes() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(&mut e, Command::Rekey);
    messages(&mut e);
    accepted(
        &mut e,
        Command::SendData {
            id,
            code: None,
            bytes: b(b"data"),
        },
    );
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelData { .. }))
    );
    let out = exchange(&mut e, offer());
    let newkeys = out
        .iter()
        .position(|o| matches!(o, TransportOutput::Packet(p) if matches!(p.message, Msg::Newkeys)))
        .unwrap();
    let data = out.iter().position(|o| matches!(o, TransportOutput::Packet(p) if matches!(p.message, Msg::ChannelData { .. }))).unwrap();
    assert!(newkeys < data);
    assert_eq!(e.channels().get(id as usize).unwrap().send_window, 60);
}

/// russh src/tests.rs:raw_no_crypto::ignore_after_peer_kexinit_during_rekey_is_allowed; RFC 4253 section 7.1.
#[test]
fn generic_messages_remain_allowed_during_rekey() {
    let mut e = connected();
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    messages(&mut e);
    receive(
        &mut e,
        Msg::Ignore {
            data: b(b"ignored"),
        },
    );
    accepted(
        &mut e,
        Command::SendGeneric(Msg::Ignore {
            data: b(b"ignored"),
        }),
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Ignore { .. }))
    );
    assert!(!e.is_closed());
}

/// RFC 4253 section 10: an unavailable transport service requires disconnection.
#[test]
fn unavailable_service_disconnects() {
    let mut e = server().keyed();
    process(
        &mut e,
        Msg::ServiceRequest {
            label: b(b"unknown@example.org"),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Disconnect { reason: 7, .. }))
    );
    assert!(e.is_closed());
}

/// RFC 4253 section 11: unknown messages receive UNIMPLEMENTED with the received sequence.
#[test]
fn unknown_message_returns_unimplemented() {
    let mut e = connected();
    let sequence = e.receive_sequence();
    process(
        &mut e,
        Msg::Unrecognized {
            number: 200,
            body: b(b""),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Unimplemented { sequence: s } if *s == sequence))
    );
}

/// RFC 4253 section 11.1: a peer disconnect closes without a reciprocal disconnect.
#[test]
fn peer_disconnect_stops_processing() {
    let mut e = connected();
    receive(
        &mut e,
        Msg::Disconnect {
            reason: 11,
            description: b(b"done"),
            lang: b(b""),
        },
    );
    assert!(e.is_closed());
    assert!(messages(&mut e).is_empty());
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Disconnected { reason: 11 }))
    );
}

/// RFC 4252 sections 4 and 5.2: none fails when authentication is required.
#[test]
fn none_lists_methods_without_authenticating() {
    let mut e = auth_started();
    let out = auth(&mut e, b"alice", b"ssh-connection", AuthMethod::None);
    failure(&out, false);
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthFailureMethods { methods, .. } if methods.has(Method::Password))));
}

/// RFC 4252 section 5.2: none succeeds when local policy requires no authentication.
#[test]
fn none_succeeds_for_an_empty_authentication_plan() {
    let mut s = server();
    s.world.plans = vec![vec![]];
    let mut e = s.auth_started();
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", AuthMethod::None)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// RFC 4252 section 5: nonexistent users and services must never authenticate.
#[test]
fn nonexistent_principals_never_authenticate() {
    for (user, service) in [
        (b"absent".as_slice(), b"ssh-connection".as_slice()),
        (b"alice", b"absent"),
    ] {
        let mut e = auth_started();
        failure(&auth(&mut e, user, service, password()), false);
        assert!(!e.authentication().accepted);
    }
}

/// RFC 4252 section 5.1: successful factors produce partial success until the plan completes.
#[test]
fn successful_factor_is_partial_until_plan_completes() {
    let mut s = server();
    s.world.plans = vec![vec![Method::Password, Method::Publickey]];
    let mut e = s.auth_started();
    let out = auth(&mut e, b"alice", b"ssh-connection", password());
    failure(&out, true);
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthFailureMethods { methods, .. } if methods.has(Method::Publickey) && !methods.has(Method::Password))));
}

/// russh tests/auth_partial_success.rs:plain_rejection_after_partial_success; RFC 4252 section 5.1.
#[test]
fn rejected_factor_after_partial_success_has_false_flag() {
    let mut s = server();
    s.world.plans = vec![vec![Method::Password, Method::Publickey]];
    let mut e = s.auth_started();
    failure(&auth(&mut e, b"alice", b"ssh-connection", password()), true);
    failure(
        &auth(
            &mut e,
            b"alice",
            b"ssh-connection",
            AuthMethod::Other {
                label: b(b"unknown@example.org"),
                fields: b(b""),
            },
        ),
        false,
    );
}

/// russh tests/auth_state_reset.rs:auth_does_not_carry_remaining_methods_across_username_change; RFC 4252 section 5.
#[test]
fn changing_principal_resets_completed_factors() {
    for (user, service) in [
        (b"absent".as_slice(), b"ssh-connection".as_slice()),
        (b"alice", b"absent"),
    ] {
        let mut s = server();
        s.world.plans = vec![vec![Method::Password, Method::Publickey]];
        let mut e = s.auth_started();
        failure(&auth(&mut e, b"alice", b"ssh-connection", password()), true);
        failure(&auth(&mut e, user, service, AuthMethod::None), false);
        assert!(e.authentication().completed.is_empty());
        failure(
            &auth(&mut e, b"alice", b"ssh-connection", AuthMethod::None),
            false,
        );
        assert!(e.authentication().completed.is_empty());
    }
}

/// RFC 4252 section 5.1: failed pipelined requests are acknowledged before the next request.
#[test]
fn pipelined_authentication_waits_for_failure_acknowledgement() {
    let mut e = auth_started();
    process(
        &mut e,
        Msg::UserauthRequest(Box::new(AuthRequest {
            user: b(b"alice"),
            service: b(b"ssh-connection"),
            method: AuthMethod::None,
        })),
    );
    receive(
        &mut e,
        Msg::UserauthRequest(Box::new(AuthRequest {
            user: b(b"alice"),
            service: b(b"ssh-connection"),
            method: password(),
        })),
    );
    assert_eq!(e.process_all(), 0);
    // One step sends the failure. Leave the next request for process_all.
    assert!(e.step(e.now()));
    let Some(TransportOutput::Packet(reply)) = sent(&mut e) else {
        panic!("expected an authentication reply");
    };
    failure(&[reply.message], false);
    assert!(e.give_below().is_none());
    assert_eq!(e.process_all(), 1);
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// RFC 4252 sections 5.1 and 5.3: success occurs once despite later authentication requests.
#[test]
fn authentication_success_is_not_repeated() {
    let mut e = connected();
    assert!(auth(&mut e, b"alice", b"ssh-connection", password()).is_empty());
}

/// RFC 4252 section 5.4: banners may precede success but may not follow it.
#[test]
fn banner_is_limited_to_authentication() {
    let mut e = auth_started();
    accepted(
        &mut e,
        Command::Banner {
            text: b(b"welcome"),
            lang: b(b""),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::UserauthBanner { .. }))
    );
    auth(&mut e, b"alice", b"ssh-connection", password());
    assert!(matches!(
        e.take_above(
            e.now(),
            Command::Banner {
                text: b(b"late"),
                lang: b(b"")
            }
        ),
        Err(TakeError::Refused)
    ));
}

fn public_keys() -> Setup {
    let mut s = server();
    s.accounts.keys = true;
    s.world.plans = vec![vec![Method::Publickey]];
    s
}

/// RFC 4252 section 7: a public key query is a probe, not proof of possession.
#[test]
fn public_key_probe_does_not_complete_a_factor() {
    let mut e = public_keys().auth_started();
    let out = auth(
        &mut e,
        b"alice",
        b"ssh-connection",
        AuthMethod::PublickeyQuery {
            alg: b(b"ssh-rsa"),
            blob: b(b"key"),
        },
    );
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthPkOk { .. })));
    assert!(!e.authentication().accepted);
    assert!(e.authentication().completed.is_empty());
    failure(
        &auth(&mut e, b"alice", b"ssh-connection", AuthMethod::None),
        false,
    );
}

/// RFC 4252 section 7: a signed request still needs a valid signature after a probe.
#[test]
fn public_key_signature_is_checked_after_probe() {
    let mut e = public_keys().auth_started();
    auth(
        &mut e,
        b"alice",
        b"ssh-connection",
        AuthMethod::PublickeyQuery {
            alg: b(b"ssh-rsa"),
            blob: b(b"key"),
        },
    );
    failure(
        &auth(
            &mut e,
            b"alice",
            b"ssh-connection",
            AuthMethod::PublickeySigned {
                alg: b(b"ssh-rsa"),
                key: b(b"key"),
                sig: b(b"invalid"),
            },
        ),
        false,
    );
}

/// RFC 4252 section 8: an expired password requires a change before success.
#[test]
fn expired_password_requires_change() {
    let mut s = server();
    s.accounts.expired = true;
    let mut e = s.auth_started();
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", password())
            .iter()
            .any(|m| matches!(m, Msg::UserauthPasswdChangereq { .. }))
    );
    assert!(!e.authentication().accepted);
    assert!(
        auth(
            &mut e,
            b"alice",
            b"ssh-connection",
            AuthMethod::PasswordChange {
                old: b(b"secret"),
                new: b(b"replacement")
            }
        )
        .iter()
        .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// RFC 4254 section 4: unsupported global requests fail only when a reply was requested.
#[test]
fn unknown_global_obeys_want_reply() {
    for want_reply in [true, false] {
        let mut e = connected();
        global(
            &mut e,
            want_reply,
            GlobalReq::Other {
                label: b(b"unknown@example.org"),
                data: b(b""),
            },
        );
        accepted(
            &mut e,
            Command::AnswerGlobal {
                accepted: true,
                allocated: 0,
            },
        );
        let out = messages(&mut e);
        assert_eq!(
            out.iter().any(|m| matches!(m, Msg::RequestFailure)),
            want_reply
        );
        assert!(!out.iter().any(|m| matches!(m, Msg::RequestSuccess { .. })));
    }
}

/// RFC 4254 section 4: global responses follow request order, omitting no-reply requests.
#[test]
fn global_replies_keep_request_order() {
    let mut e = connected();
    global(
        &mut e,
        true,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    global(
        &mut e,
        false,
        GlobalReq::Other {
            label: b(b"unknown@example.org"),
            data: b(b""),
        },
    );
    global(
        &mut e,
        true,
        GlobalReq::Other {
            label: b(b"unknown@example.org"),
            data: b(b""),
        },
    );
    for _ in 0..3 {
        accepted(
            &mut e,
            Command::AnswerGlobal {
                accepted: true,
                allocated: 0,
            },
        );
    }
    let out = messages(&mut e);
    let success = out
        .iter()
        .position(|m| matches!(m, Msg::RequestSuccess { .. }))
        .unwrap();
    let failure = out
        .iter()
        .position(|m| matches!(m, Msg::RequestFailure))
        .unwrap();
    assert!(success < failure);
}

/// RFC 4254 section 7.1: a zero-port request reports the allocated unprivileged port.
#[test]
fn dynamic_forward_reports_allocated_port() {
    let s = server();
    let codec = s.world.clone();
    let mut e = s.connected();
    global(
        &mut e,
        true,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 0,
        },
    );
    accepted(
        &mut e,
        Command::AnswerGlobal {
            accepted: true,
            allocated: 2222,
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::RequestSuccess { data }
        if codec.parse_bound_port(data) == Some(2222)))
    );
    assert!(e.local_forwards().get(0).is_some_and(|f| f.port == 2222));
}

/// The world is asked about a port with the engine's own list of listeners,
/// not a copy of it for each request.
#[test]
fn a_forward_request_copies_no_listener() {
    let s = server();
    let holders = s.world.holders.clone();
    let mut e = s.connected();
    for port in [2222, 2223] {
        let addr = b(b"localhost");
        global(&mut e, true, GlobalReq::TcpipForward { addr, port });
        accepted(
            &mut e,
            Command::AnswerGlobal {
                accepted: true,
                allocated: 0,
            },
        );
        notices(&mut e);
    }
    assert_eq!(e.local_forwards().len(), 2);
    assert_eq!(holders.get(), 1);
}

/// RFC 4254 section 7.1: allocating a reserved port for a zero-port reply is forbidden.
#[test]
fn dynamic_forward_does_not_allocate_a_privileged_port() {
    let mut e = connected();
    global(
        &mut e,
        true,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 0,
        },
    );
    accepted(
        &mut e,
        Command::AnswerGlobal {
            accepted: true,
            allocated: 22,
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::RequestFailure))
    );
    assert_eq!(e.local_forwards().len(), 0);
}

/// RFC 4254 section 7.1: cancellation removes the matching listener.
#[test]
fn cancelling_forward_removes_listener() {
    let mut e = connected();
    global(
        &mut e,
        true,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    accepted(
        &mut e,
        Command::AnswerGlobal {
            accepted: true,
            allocated: 0,
        },
    );
    messages(&mut e);
    notices(&mut e);
    global(
        &mut e,
        true,
        GlobalReq::CancelTcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    accepted(
        &mut e,
        Command::AnswerGlobal {
            accepted: true,
            allocated: 0,
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::RequestSuccess { .. }))
    );
    assert_eq!(e.local_forwards().len(), 0);
}

fn forwarded(port: u32) -> ChanType<Buf> {
    ChanType::ForwardedTcpip {
        conn_addr: b(b"localhost"),
        conn_port: port,
        orig_addr: b(b"127.0.0.1"),
        orig_port: 40000,
    }
}

fn ask_remote_forward(e: &mut Engine, request: GlobalReq<Buf>) {
    accepted(
        e,
        Command::GlobalRequest {
            want_reply: true,
            request,
        },
    );
    messages(e);
}

/// RFC 4254 sections 7.1 and 7.2: a refused duplicate forward leaves the earlier
/// granted one. OpenSSH's sshd keeps the first listener when a second bind of the
/// same port fails, so its forwarded opens must still be offered.
#[test]
fn duplicate_forward_failure_preserves_existing_grant() {
    let mut e = connected();
    ask_remote_forward(
        &mut e,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(&mut e, Msg::RequestSuccess { data: b(b"") });
    notices(&mut e);
    ask_remote_forward(
        &mut e,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(&mut e, Msg::RequestFailure);
    notices(&mut e);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(forwarded(2222)),
        },
    );
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelOpenFailure { .. }))
    );
}

/// RFC 4254 section 7.1: failed cancellation leaves the earlier forwarding active.
#[test]
fn failed_cancellation_preserves_remote_forward() {
    let mut e = connected();
    ask_remote_forward(
        &mut e,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(&mut e, Msg::RequestSuccess { data: b(b"") });
    notices(&mut e);
    ask_remote_forward(
        &mut e,
        GlobalReq::CancelTcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(&mut e, Msg::RequestFailure);
    notices(&mut e);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(forwarded(2222)),
        },
    );
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
}

/// RFC 4254 section 7.2: reject forwarded connections for ports never requested.
#[test]
fn unsolicited_forwarded_channel_is_rejected() {
    let mut e = connected();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(forwarded(2222)),
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 17,
            reason: 1,
            ..
        }
    )));
    assert!(
        !notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
}

/// RFC 4254 section 5.1: unknown channel types fail with the registered reason.
#[test]
fn unknown_channel_type_has_open_failure_reason() {
    let mut e = connected();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(ChanType::Other {
                label: b(b"unknown@example.org"),
                data: b(b""),
            }),
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 17,
            reason: 3,
            ..
        }
    )));
    assert_eq!(e.channels().len(), 0);
    assert_eq!(e.openings().len(), 0);
}

/// RFC 4254 section 5.1: the application may reject an open without creating a channel.
#[test]
fn rejected_channel_open_releases_pending_state() {
    let mut e = connected();
    let id = pending_open(&mut e, 17, 64, 32);
    accepted(
        &mut e,
        Command::AnswerOpen {
            id,
            accepted: false,
            reason: 1,
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 17,
            reason: 1,
            ..
        }
    )));
    assert!(e.openings().get(id as usize).is_none());
    assert!(e.channels().get(id as usize).is_none());
}

/// RFC 4254 section 5.1: a local open becomes a channel on peer confirmation.
#[test]
fn local_open_confirmation_installs_peer_limits() {
    let mut e = connected();
    accepted(&mut e, Command::OpenLocal(ChanType::Session));
    let id = messages(&mut e)
        .into_iter()
        .find_map(|m| match m {
            Msg::ChannelOpen { sender, .. } => Some(sender),
            _ => None,
        })
        .unwrap();
    process(
        &mut e,
        Msg::ChannelOpenConfirmation {
            recipient: id,
            sender: 17,
            window: 23,
            max_packet: 11,
            data: b(b""),
        },
    );
    let ch = e.channels().get(id as usize).unwrap();
    assert_eq!(ch.peer, 17);
    assert_eq!(ch.send_window, 23);
    assert_eq!(ch.peer_max, 11);
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Opened { id: opened } if *opened == id))
    );
}

/// RFC 4254 section 5.1: a failed local open leaves no channel and reports the reason.
#[test]
fn local_open_failure_releases_number() {
    let mut e = connected();
    accepted(&mut e, Command::OpenLocal(ChanType::Session));
    let id = messages(&mut e)
        .into_iter()
        .find_map(|m| match m {
            Msg::ChannelOpen { sender, .. } => Some(sender),
            _ => None,
        })
        .unwrap();
    process(
        &mut e,
        Msg::ChannelOpenFailure {
            recipient: id,
            reason: 4,
            description: b(b"busy"),
            lang: b(b""),
        },
    );
    assert!(e.channels().get(id as usize).is_none());
    assert!(e.openings().get(id as usize).is_none());
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenFailed { id: failed, reason: 4 } if *failed == id))
    );
}

/// RFC 4254 section 5.2: normal and extended data consume the same receive window.
#[test]
fn ordinary_and_extended_data_share_window() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(&[0; 32]),
        },
    );
    process(
        &mut e,
        Msg::ChannelExtendedData {
            recipient: id,
            code: 1,
            data: b(&[0; 32]),
        },
    );
    assert_eq!(e.channels().get(id as usize).unwrap().receive_window, 0);
    accepted(&mut e, Command::Read { id, bytes: 32 });
    accepted(&mut e, Command::Read { id, bytes: 32 });
    let out = notices(&mut e);
    assert!(out.iter().any(
        |n| matches!(n, Notice::Data { code: None, bytes, .. } if bytes.as_ref().len() == 32)
    ));
    assert!(out.iter().any(
        |n| matches!(n, Notice::Data { code: Some(1), bytes, .. } if bytes.as_ref().len() == 32)
    ));
    accepted(&mut e, Command::GrantWindow { id, bytes: 64 });
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelWindowAdjust {
            recipient: 17,
            bytes: 64
        }
    )));
    assert_eq!(e.channels().get(id as usize).unwrap().receive_window, 64);
}

/// RFC 4254 section 5.2: queued normal and extended output both reserve peer window.
#[test]
fn outgoing_data_respects_window_and_maximum_packet() {
    let mut e = connected();
    let id = channel(&mut e, 17, 40, 24);
    assert!(matches!(
        e.take_above(
            e.now(),
            Command::SendData {
                id,
                code: None,
                bytes: b(&[0; 25])
            }
        ),
        Err(TakeError::Refused)
    ));
    accepted(
        &mut e,
        Command::SendData {
            id,
            code: None,
            bytes: b(&[0; 24]),
        },
    );
    accepted(
        &mut e,
        Command::SendData {
            id,
            code: Some(1),
            bytes: b(&[0; 16]),
        },
    );
    assert_eq!(e.channels().get(id as usize).unwrap().send_window, 0);
    assert!(matches!(
        e.take_above(
            e.now(),
            Command::SendData {
                id,
                code: None,
                bytes: b(b"x")
            }
        ),
        Err(TakeError::Refused)
    ));
    let out = messages(&mut e);
    assert!(
        out.iter()
            .any(|m| matches!(m, Msg::ChannelData { data, .. } if data.as_ref().len() == 24))
    );
    assert!(
        out.iter().any(
            |m| matches!(m, Msg::ChannelExtendedData { data, .. } if data.as_ref().len() == 16)
        )
    );
    process(
        &mut e,
        Msg::ChannelWindowAdjust {
            recipient: id,
            bytes: 8,
        },
    );
    assert_eq!(e.channels().get(id as usize).unwrap().send_window, 8);
    accepted(
        &mut e,
        Command::SendData {
            id,
            code: None,
            bytes: b(&[0; 8]),
        },
    );
}

/// RFC 4254 section 5.2: local grants cannot increase a receive window past the uint32 limit.
#[test]
fn window_grants_do_not_wrap() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(
        &mut e,
        Command::GrantWindow {
            id,
            bytes: u32::MAX - 64,
        },
    );
    messages(&mut e);
    assert!(matches!(
        e.take_above(e.now(), Command::GrantWindow { id, bytes: 1 }),
        Err(TakeError::Refused)
    ));
    assert_eq!(
        e.channels().get(id as usize).unwrap().receive_window,
        u32::MAX
    );
}

/// RFC 4254 section 5.3: EOF consumes no window and reverse data is still permitted.
#[test]
fn peer_eof_preserves_reverse_direction_at_zero_window() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(&[0; 32]),
        },
    );
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(&[0; 32]),
        },
    );
    process(&mut e, Msg::ChannelEof { recipient: id });
    assert!(matches!(
        e.take_above(e.now(), Command::DeliverEof { id }),
        Err(TakeError::Disabled)
    ));
    accepted(&mut e, Command::Read { id, bytes: 32 });
    accepted(&mut e, Command::Read { id, bytes: 32 });
    accepted(&mut e, Command::DeliverEof { id });
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Eof { id: eof } if *eof == id))
    );
    accepted(
        &mut e,
        Command::SendData {
            id,
            code: None,
            bytes: b(b"reverse"),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelData { recipient: 17, .. }))
    );
}

/// RFC 4254 section 5.3: once local EOF is sent, normal and extended output must stop.
#[test]
fn local_eof_stops_output_but_keeps_input() {
    let mut e = connected();
    let id = channel(&mut e, 17, 0, 32);
    accepted(&mut e, Command::EndOutput { id });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelEof { recipient: 17 }))
    );
    for code in [None, Some(1)] {
        assert!(matches!(
            e.take_above(
                e.now(),
                Command::SendData {
                    id,
                    code,
                    bytes: b(b"x")
                }
            ),
            Err(TakeError::Refused)
        ));
    }
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(b"reverse"),
        },
    );
    accepted(&mut e, Command::Read { id, bytes: 7 });
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Data { .. }))
    );
}

/// RFC 4254 section 5.3: peer CLOSE requires a response even without preceding EOF.
#[test]
fn peer_close_without_eof_is_answered_and_retires() {
    let mut e = connected();
    let id = channel(&mut e, 17, 0, 32);
    process(&mut e, Msg::ChannelClose { recipient: id });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelClose { recipient: 17 }))
    );
    accepted(&mut e, Command::Retire { id });
    assert!(e.channels().get(id as usize).is_none());
}

/// RFC 4254 section 5.3: crossed close messages need no second response.
#[test]
fn crossed_close_is_not_sent_twice() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(&mut e, Command::CloseChannel { id });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelClose { .. }))
    );
    assert!(matches!(
        e.take_above(e.now(), Command::Retire { id }),
        Err(TakeError::Disabled)
    ));
    process(&mut e, Msg::ChannelClose { recipient: id });
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelClose { .. }))
    );
    accepted(&mut e, Command::Retire { id });
    assert!(e.channels().get(id as usize).is_none());
}

/// RFC 4254 section 5.3: CLOSE must terminate local channel output.
#[test]
fn local_close_stops_output_and_preserves_queued_data_order() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(
        &mut e,
        Command::SendData {
            id,
            code: None,
            bytes: b(b"data"),
        },
    );
    accepted(&mut e, Command::CloseChannel { id });
    assert!(matches!(
        e.take_above(
            e.now(),
            Command::SendData {
                id,
                code: None,
                bytes: b(b"late")
            }
        ),
        Err(TakeError::Refused)
    ));
    let out = messages(&mut e);
    let data = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelData { .. }))
        .unwrap();
    let close = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelClose { .. }))
        .unwrap();
    assert!(data < close);
}

/// RFC 4254 section 5.4: unsupported requests fail only when want-reply is true.
#[test]
fn channel_requests_obey_want_reply() {
    for want_reply in [true, false] {
        let mut e = connected();
        let id = channel(&mut e, 17, 64, 32);
        request(
            &mut e,
            id,
            want_reply,
            ChanReq::Other {
                label: b(b"unknown@example.org"),
                data: b(b""),
            },
        );
        accepted(&mut e, Command::AnswerRequest { id, accepted: true });
        let out = messages(&mut e);
        assert_eq!(
            out.iter()
                .any(|m| matches!(m, Msg::ChannelFailure { recipient: 17 })),
            want_reply
        );
        assert!(!out.iter().any(|m| matches!(m, Msg::ChannelSuccess { .. })));
    }
}

/// RFC 4254 section 5.4: replies are ordered per channel while separate channels may interleave.
#[test]
fn channel_request_reply_order_is_per_channel() {
    let mut e = connected();
    let a = channel(&mut e, 17, 64, 32);
    let c = channel(&mut e, 29, 64, 32);
    request(&mut e, a, true, ChanReq::Shell);
    request(
        &mut e,
        a,
        true,
        ChanReq::Other {
            label: b(b"unknown@example.org"),
            data: b(b""),
        },
    );
    request(&mut e, c, true, ChanReq::Shell);
    for id in [c, a, a] {
        accepted(&mut e, Command::AnswerRequest { id, accepted: true });
    }
    let out = messages(&mut e);
    let independent = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelSuccess { recipient: 29 }))
        .unwrap();
    let success = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelSuccess { recipient: 17 }))
        .unwrap();
    let failure = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelFailure { recipient: 17 }))
        .unwrap();
    assert!(independent < success && success < failure);
}

/// RFC 4254 section 6.5: one successful shell, exec or subsystem is allowed per session.
#[test]
fn program_start_success_is_shared_across_request_kinds() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    request(&mut e, id, true, ChanReq::Shell);
    accepted(&mut e, Command::AnswerRequest { id, accepted: true });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelSuccess { .. }))
    );
    for r in [
        ChanReq::Exec {
            command: b(b"true"),
        },
        ChanReq::Subsystem { label: b(b"sftp") },
    ] {
        request(&mut e, id, true, r);
        accepted(&mut e, Command::AnswerRequest { id, accepted: true });
        assert!(
            messages(&mut e)
                .iter()
                .any(|m| matches!(m, Msg::ChannelFailure { .. }))
        );
    }
}

/// RFC 4254 section 6.5: a rejected start does not prevent a later successful start.
#[test]
fn failed_program_start_can_be_retried() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    request(
        &mut e,
        id,
        true,
        ChanReq::Subsystem {
            label: b(b"absent"),
        },
    );
    accepted(
        &mut e,
        Command::AnswerRequest {
            id,
            accepted: false,
        },
    );
    messages(&mut e);
    request(&mut e, id, true, ChanReq::Shell);
    accepted(&mut e, Command::AnswerRequest { id, accepted: true });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelSuccess { .. }))
    );
}

/// RFC 4254 section 6.10: exit status is sent without a reply request, before CLOSE.
#[test]
fn exit_status_precedes_close() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(
        &mut e,
        Command::ProgramExit {
            id,
            exit: ChanReq::ExitStatus { status: 0 },
        },
    );
    accepted(&mut e, Command::CloseAfterExit { id });
    let out = messages(&mut e);
    let status = out.iter().position(|m| matches!(m, Msg::ChannelRequest { want_reply: false, request, .. } if matches!(**request, ChanReq::ExitStatus { .. }))).unwrap();
    let close = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelClose { .. }))
        .unwrap();
    assert!(status < close);
}

fn x11() -> ChanType<Buf> {
    ChanType::X11 {
        addr: b(b"127.0.0.1"),
        port: 40000,
    }
}

/// RFC 4254 section 6.3.2: unsolicited X11 channels must be rejected.
#[test]
fn unsolicited_x11_is_rejected() {
    let mut e = connected();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(x11()),
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 17,
            reason: 1,
            ..
        }
    )));
}

/// RFC 4254 section 6.3.1: "No more connections will be forwarded after the first."
/// A single-connection grant spent by an X11 open that arrives before the request's
/// CHANNEL_SUCCESS stays spent.
#[test]
fn x11_success_reply_does_not_restore_spent_single_grant() {
    let mut e = connected();
    accepted(&mut e, Command::OpenLocal(ChanType::Session));
    let session = messages(&mut e)
        .into_iter()
        .find_map(|m| match m {
            Msg::ChannelOpen { sender, .. } => Some(sender),
            _ => None,
        })
        .unwrap();
    process(
        &mut e,
        Msg::ChannelOpenConfirmation {
            recipient: session,
            sender: 17,
            window: 64,
            max_packet: 32,
            data: b(b""),
        },
    );
    notices(&mut e);
    accepted(
        &mut e,
        Command::ChannelRequest {
            id: session,
            want_reply: true,
            request: ChanReq::X11Req {
                single: true,
                protocol: b(b"MIT-MAGIC-COOKIE-1"),
                cookie: b(b"cookie"),
                screen: 0,
            },
        },
    );
    messages(&mut e);
    notices(&mut e);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 29,
            window: 64,
            max_packet: 32,
            kind: Box::new(x11()),
        },
    );
    let first = notices(&mut e)
        .into_iter()
        .find_map(|n| match n {
            Notice::OpenRequested { id, .. } => Some(id),
            _ => None,
        })
        .unwrap();
    accepted(
        &mut e,
        Command::AnswerOpen {
            id: first,
            accepted: true,
            reason: 1,
        },
    );
    messages(&mut e);
    notices(&mut e);
    process(&mut e, Msg::ChannelSuccess { recipient: session });
    notices(&mut e);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 31,
            window: 64,
            max_packet: 32,
            kind: Box::new(x11()),
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 31,
            reason: 1,
            ..
        }
    )));
    assert!(
        !notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
}

/// RFC 4253 section 8: an out-of-range peer DH value aborts key exchange.
#[test]
fn invalid_dh_value_aborts_key_exchange() {
    let mut e = identified();
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: 0 });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Disconnect { reason: 3, .. }))
    );
    assert!(e.is_closed());
}

/// RFC 4253 sections 6.4 and 9: packet sequence numbers continue across a rekey.
#[test]
fn sequence_numbers_continue_across_rekey() {
    let mut e = connected();
    let send = next_send_sequence(&mut e.clone());
    let receive = e.receive_sequence();
    let out = exchange(&mut e, offer());
    let mut expected = send;
    for o in out {
        if let TransportOutput::Packet(p) = o {
            assert_eq!(p.sequence, expected);
            expected = expected.wrapping_add(1);
        }
    }
    assert!(e.receive_sequence() > receive);
    assert_eq!(next_send_sequence(&mut e.clone()), expected);
}

fn signed_key(e: &Engine, key: &[u8]) -> AuthMethod<Buf> {
    signed_key_with(e, b"ssh-rsa", key)
}

fn signed_key_with(e: &Engine, alg: &[u8], key: &[u8]) -> AuthMethod<Buf> {
    let fields = [
        Field::Str(e.session_id().cloned().unwrap()),
        Field::Byte(50),
        Field::Str(b(b"alice")),
        Field::Str(b(b"ssh-connection")),
        Field::Name(Method::Publickey),
        Field::Byte(1),
        Field::Str(b(alg)),
        Field::Str(b(key)),
        Field::Str(b(key)),
    ];
    AuthMethod::PublickeySigned {
        alg: b(alg),
        key: b(key),
        sig: digest(&fields),
    }
}

/// RFC 4252 section 7: authorized signed public keys can complete authentication without a probe.
#[test]
fn signed_public_key_can_authenticate_without_probe() {
    let mut e = public_keys().auth_started();
    let method = signed_key(&e, b"key");
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", method)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

fn two_factors(plan: [Method; 2]) -> Setup {
    let mut s = public_keys();
    s.world.plans = vec![plan.to_vec()];
    s
}

/// RFC 4252 section 5.1: the same key again, under any signature algorithm,
/// is no second factor. Another key is.
#[test]
fn a_plan_of_two_keys_takes_two_different_keys() {
    let mut e = two_factors([Method::Publickey; 2]).auth_started();
    let first = signed_key(&e, b"key");
    failure(&auth(&mut e, b"alice", b"ssh-connection", first), true);
    let again = AuthMethod::PublickeyQuery {
        alg: b(b"ssh-rsa"),
        blob: b(b"key"),
    };
    failure(&auth(&mut e, b"alice", b"ssh-connection", again), false);
    for alg in [&b"ssh-rsa"[..], b"rsa-sha2-256"] {
        let again = signed_key_with(&e, alg, b"key");
        failure(&auth(&mut e, b"alice", b"ssh-connection", again), false);
    }
    let second = signed_key(&e, b"second key");
    let out = auth(&mut e, b"alice", b"ssh-connection", second);
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthSuccess)));
}

/// RFC 4252 sections 7, 9: one key is one factor, also when it is the user's
/// and the host's.
#[test]
fn a_key_is_not_both_a_users_and_a_hosts_factor() {
    let mut e = two_factors([Method::Publickey, Method::Hostbased]).auth_started();
    let users = signed_key(&e, b"host-key");
    failure(&auth(&mut e, b"alice", b"ssh-connection", users), true);
    let hosts = hostbased(&e, b"alice", true);
    failure(&auth(&mut e, b"alice", b"ssh-connection", hosts), false);
}

/// RFC 4252 section 5: what one user has shown is forgotten when the request
/// names another, the keys too.
#[test]
fn a_used_key_is_forgotten_with_the_factors() {
    let mut e = two_factors([Method::Publickey; 2]).auth_started();
    for _ in 0..2 {
        let first = signed_key(&e, b"key");
        failure(&auth(&mut e, b"alice", b"ssh-connection", first), true);
        failure(
            &auth(&mut e, b"bob", b"ssh-connection", AuthMethod::None),
            false,
        );
    }
}

/// russh src/server/encrypted.rs:tests::signed_publickey_request_cannot_reuse_pk_ok_for_a_different_key; RFC 4252 section 7.
#[test]
fn public_key_probe_does_not_authorize_another_key() {
    let mut e = public_keys().auth_started();
    auth(
        &mut e,
        b"alice",
        b"ssh-connection",
        AuthMethod::PublickeyQuery {
            alg: b(b"ssh-rsa"),
            blob: b(b"key"),
        },
    );
    let method = signed_key(&e, b"unauthorized");
    failure(&auth(&mut e, b"alice", b"ssh-connection", method), false);
}

/// RFC 4252 section 5.1: a later request abandons a public key continuation without an extra failure.
#[test]
fn password_can_replace_public_key_continuation() {
    let mut s = server();
    s.accounts.keys = true;
    let mut e = s.auth_started();
    auth(
        &mut e,
        b"alice",
        b"ssh-connection",
        AuthMethod::PublickeyQuery {
            alg: b(b"ssh-rsa"),
            blob: b(b"key"),
        },
    );
    let out = auth(&mut e, b"alice", b"ssh-connection", password());
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthSuccess)));
    assert!(
        !out.iter()
            .any(|m| matches!(m, Msg::UserauthFailureMethods { .. }))
    );
}

/// RFC 4252 section 7: accepted public key probes are not failed authentication attempts.
#[test]
fn public_key_probes_do_not_consume_failure_budget() {
    let mut s = server();
    s.accounts.keys = true;
    s.set = |s| s.failed_logins(1);
    let mut e = s.auth_started();
    for _ in 0..3 {
        let out = auth(
            &mut e,
            b"alice",
            b"ssh-connection",
            AuthMethod::PublickeyQuery {
                alg: b(b"ssh-rsa"),
                blob: b(b"key"),
            },
        );
        assert!(out.iter().any(|m| matches!(m, Msg::UserauthPkOk { .. })));
        assert!(!e.is_closed());
    }
}

/// RFC 4254 section 5.3: receipt of CLOSE stops all local output on the channel.
#[test]
fn peer_close_stops_normal_and_extended_output() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    process(&mut e, Msg::ChannelClose { recipient: id });
    messages(&mut e);
    for code in [None, Some(1)] {
        assert!(matches!(
            e.take_above(
                e.now(),
                Command::SendData {
                    id,
                    code,
                    bytes: b(b"late")
                }
            ),
            Err(TakeError::Refused)
        ));
    }
    assert!(matches!(
        e.take_above(e.now(), Command::EndOutput { id }),
        Err(TakeError::Refused)
    ));
}

/// RFC 4254 section 7.1: incoming forwarded opens remain permitted until cancellation is acknowledged.
#[test]
fn pending_cancellation_preserves_in_flight_forwarded_opens() {
    let mut e = connected();
    ask_remote_forward(
        &mut e,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(&mut e, Msg::RequestSuccess { data: b(b"") });
    notices(&mut e);
    ask_remote_forward(
        &mut e,
        GlobalReq::CancelTcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(forwarded(2222)),
        },
    );
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
    process(&mut e, Msg::RequestSuccess { data: b(b"") });
    notices(&mut e);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 29,
            window: 64,
            max_packet: 32,
            kind: Box::new(forwarded(2222)),
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 29,
            reason: 1,
            ..
        }
    )));
}

/// OpenSSH regress/forwarding.sh; RFC 4254 section 7.2: direct TCP channels do not require a prior forwarding request.
#[test]
fn direct_tcp_channel_needs_no_global_forward_request() {
    let mut e = connected();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(ChanType::DirectTcpip {
                host: b(b"localhost"),
                port: 2222,
                orig_addr: b(b"127.0.0.1"),
                orig_port: 40000,
            }),
        },
    );
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
}

/// RFC 4252 section 6: connection messages before authentication require disconnection.
#[test]
fn connection_messages_before_authentication_disconnect() {
    let mut e = auth_started();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(ChanType::Session),
        },
    );
    assert!(e.is_closed());
    assert!(
        !notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
}

/// RFC 4252 section 7: unsupported public key algorithms must be rejected.
#[test]
fn unsupported_public_key_algorithm_is_rejected() {
    let mut e = public_keys().auth_started();
    failure(
        &auth(
            &mut e,
            b"alice",
            b"ssh-connection",
            AuthMethod::PublickeyQuery {
                alg: b(b"unknown@example.org"),
                blob: b(b"key"),
            },
        ),
        false,
    );
}

/// RFC 4252 section 7: a signature is bound to the user and service fields of its request.
#[test]
fn public_key_signature_cannot_cross_request_principals() {
    for (user, service) in [
        (b"bob".as_slice(), b"ssh-connection".as_slice()),
        (b"alice", b"other-service"),
    ] {
        let mut e = public_keys().auth_started();
        let method = signed_key(&e, b"key");
        failure(&auth(&mut e, user, service, method), false);
    }
}

/// RFC 4253 sections 7.2 and 9: authentication after rekey keeps the original session identifier.
#[test]
fn authentication_after_rekey_uses_first_session_identifier() {
    let mut e = public_keys().auth_started();
    let method = signed_key(&e, b"key");
    exchange(&mut e, offer());
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", method)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// RFC 4253 section 7.1: responding to crossed rekey offers sends no additional KEXINIT.
#[test]
fn crossed_rekey_does_not_repeat_kexinit() {
    let mut e = connected();
    accepted(&mut e, Command::Rekey);
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_)))
    );
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_)))
    );
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    messages(&mut e);
    receive(&mut e, Msg::Newkeys);
    assert!(!e.is_closed());
}

/// RFC 4253 sections 7.1 and 9: peer-initiated rekey gets an offer and new keys.
#[test]
fn peer_rekey_gets_a_server_offer() {
    let mut e = connected();
    let epoch = e.send_epoch();
    let out = exchange(&mut e, offer());
    assert!(
        out.iter().any(
            |o| matches!(o, TransportOutput::Packet(p) if matches!(p.message, Msg::Kexinit(_)))
        )
    );
    assert_eq!(e.send_epoch(), epoch + 1);
    assert_eq!(e.receive_epoch(), epoch + 1);
}

/// RFC 4253 section 11.4: unknown message replies retain order and the original packet sequence.
#[test]
fn unknown_message_replies_keep_sequences_across_ignored_packets() {
    let mut e = connected();
    let first = e.receive_sequence();
    process(
        &mut e,
        Msg::Unrecognized {
            number: 200,
            body: b(b""),
        },
    );
    receive(
        &mut e,
        Msg::Ignore {
            data: b(b"ignored"),
        },
    );
    let second = e.receive_sequence();
    process(
        &mut e,
        Msg::Unrecognized {
            number: 201,
            body: b(b""),
        },
    );
    let out = messages(&mut e);
    let a = out
        .iter()
        .position(|m| matches!(m, Msg::Unimplemented { sequence } if *sequence == first))
        .unwrap();
    let c = out
        .iter()
        .position(|m| matches!(m, Msg::Unimplemented { sequence } if *sequence == second))
        .unwrap();
    assert!(a < c);
}

/// RFC 4252 section 7: user authentication algorithms are independent of transport host-key choice.
#[test]
fn public_key_authentication_is_independent_of_transport_host_key() {
    let mut e = public_keys().identified();
    let mut k = offer();
    k.host_key = bs(&[b"ssh-dss"]);
    exchange(&mut e, k);
    process(
        &mut e,
        Msg::ServiceRequest {
            label: b(b"ssh-userauth"),
        },
    );
    messages(&mut e);
    let method = signed_key(&e, b"key");
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", method)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

fn hostbased(e: &Engine, user: &[u8], valid_signature: bool) -> AuthMethod<Buf> {
    let fields = [
        Field::Str(e.session_id().cloned().unwrap()),
        Field::Byte(50),
        Field::Str(b(user)),
        Field::Str(b(b"ssh-connection")),
        Field::Name(Method::Hostbased),
        Field::Str(b(b"ssh-rsa")),
        Field::Str(b(b"host-key")),
        Field::Str(b(b"client.example.org")),
        Field::Str(b(b"client-user")),
        Field::Str(b(b"host-key")),
    ];
    AuthMethod::Hostbased {
        alg: b(b"ssh-rsa"),
        key: b(b"host-key"),
        host: b(b"client.example.org"),
        client_user: b(b"client-user"),
        sig: if valid_signature {
            digest(&fields)
        } else {
            b(b"invalid")
        },
    }
}

/// RFC 4252 section 9: hostbased authentication requires host ownership, login permission and signature.
#[test]
fn hostbased_checks_each_authorization_and_signature() {
    for (host_allowed, login_allowed, signature) in [
        (false, true, true),
        (true, false, true),
        (true, true, false),
    ] {
        let mut s = server();
        s.world.plans = vec![vec![Method::Hostbased]];
        s.world.host_allowed = host_allowed;
        s.world.login_allowed = login_allowed;
        let mut e = s.auth_started();
        let method = hostbased(&e, b"alice", signature);
        failure(&auth(&mut e, b"alice", b"ssh-connection", method), false);
    }
    let mut s = server();
    s.world.plans = vec![vec![Method::Hostbased]];
    let mut e = s.auth_started();
    let method = hostbased(&e, b"alice", true);
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", method)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// RFC 4252 section 5: the program is asked about the account, however the
/// client writes its name, and is told that name.
#[test]
fn every_question_about_a_user_names_the_account() {
    let mut e = auth_started();
    let out = auth(&mut e, b"Alice", b"ssh-connection", password());
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthSuccess)));
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Authenticated { user, .. } if user.as_ref() == b"alice"))
    );
    let id = channel(&mut e, 17, 64, 32);
    request(&mut e, id, true, ChanReq::Shell);
    accepted(&mut e, Command::AnswerRequest { id, accepted: true });
    global(
        &mut e,
        true,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    accepted(
        &mut e,
        Command::AnswerGlobal {
            accepted: true,
            allocated: 0,
        },
    );
    let out = messages(&mut e);
    assert!(out.iter().any(|m| matches!(m, Msg::ChannelSuccess { .. })));
    assert!(out.iter().any(|m| matches!(m, Msg::RequestSuccess { .. })));
    accepted(&mut e, Command::OpenLocal(ChanType::Session));
}

/// RFC 4252 section 9: the host may log the account in, and the signature
/// covers the name as the client wrote it.
#[test]
fn a_host_logs_in_an_account_under_another_spelling() {
    let mut s = server();
    s.world.plans = vec![vec![Method::Hostbased]];
    let mut e = s.auth_started();
    let method = hostbased(&e, b"Alice", true);
    let out = auth(&mut e, b"Alice", b"ssh-connection", method);
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthSuccess)));
}

/// OpenSSH regress/forwarding.sh; RFC 4254 section 7.2: forwarded TCP channels survive session closure.
#[test]
fn closing_session_does_not_close_direct_tcp_channel() {
    let mut e = connected();
    let session = channel(&mut e, 17, 64, 32);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 29,
            window: 64,
            max_packet: 32,
            kind: Box::new(ChanType::DirectTcpip {
                host: b(b"localhost"),
                port: 2222,
                orig_addr: b(b"127.0.0.1"),
                orig_port: 40000,
            }),
        },
    );
    let id = notices(&mut e)
        .into_iter()
        .find_map(|n| match n {
            Notice::OpenRequested { id, .. } => Some(id),
            _ => None,
        })
        .unwrap();
    accepted(
        &mut e,
        Command::AnswerOpen {
            id,
            accepted: true,
            reason: 1,
        },
    );
    messages(&mut e);
    notices(&mut e);
    process(&mut e, Msg::ChannelClose { recipient: session });
    messages(&mut e);
    accepted(&mut e, Command::Retire { id: session });
    notices(&mut e);
    accepted(
        &mut e,
        Command::SendData {
            id,
            code: None,
            bytes: b(b"data"),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelData { recipient: 29, .. }))
    );
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(b"reply"),
        },
    );
    accepted(&mut e, Command::Read { id, bytes: 5 });
    assert!(notices(&mut e).iter().any(|n| matches!(n, Notice::Data { id: channel, bytes, .. } if *channel == id && bytes.as_ref().len() == 5)));
}
