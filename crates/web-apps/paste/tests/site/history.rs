use super::{DAY, NOW, body, send, site, start};
use fictionet_web_app_paste::{Action, Draft, Error, Event, Pastes, Start};

#[test]
fn seeded_content_and_every_revision_survive_replay_and_removal() {
    let json = r#"{"pastes":[{"key":"Hu88r9KZ","author":"Ann","created":1700000000,
        "draft":{"text":"original"}}]}"#;
    let start = Start {
        users: start().users,
        ..serde_json::from_str(json).unwrap()
    };
    let mut site = Pastes::new(start.clone()).unwrap();
    let key = "Hu88r9KZ";
    assert_eq!(
        body(send(&mut site, NOW, None, "GET", "/raw/Hu88r9KZ", "")),
        "original"
    );
    let untouched = site.clone();
    for (time, value) in [(NOW + 1, "second"), (NOW + 2, "last")] {
        let paste = Draft {
            text: value.into(),
            ..Draft::default()
        };
        site.act(
            Some("ann"),
            time,
            Action::Edit {
                key: key.into(),
                paste,
            },
        )
        .unwrap();
    }
    site.act(Some("ANN"), NOW + 3, Action::Delete { key: key.into() })
        .unwrap();
    assert_eq!(
        send(&mut site, i64::MAX, Some("Ann"), "GET", "/Hu88r9KZ", "").status,
        404
    );
    let stored = site.paste(key).unwrap();
    assert_eq!(stored.previous.len(), 2);
    assert_eq!(&*stored.previous[0].1.text, "original");
    assert_eq!(&*stored.previous[1].1.text, "second");
    assert_eq!(&*stored.draft.text, "last");
    assert_eq!(stored.deleted, Some(NOW + 3));
    assert_eq!(&*untouched.paste(key).unwrap().draft.text, "original");
    let mut replay = Pastes::new(start).unwrap();
    for event in site.events() {
        let line = serde_json::to_string(event).unwrap();
        let Event { user, time, action } = serde_json::from_str(&line).unwrap();
        if time > NOW {
            assert_eq!(user.as_deref(), Some("Ann"));
        }
        replay.act(user.as_deref(), time, action).unwrap();
    }
    assert_eq!(site, replay);
}

#[test]
fn expiration_is_exact_and_does_not_remove_the_stored_text() {
    for (expiry, lifetime) in [
        ("10M", 600),
        ("1H", 3600),
        ("1D", DAY),
        ("1W", DAY * 7),
        ("2W", DAY * 14),
        ("1M", DAY * 30),
        ("6M", DAY * 180),
        ("1Y", DAY * 365),
    ] {
        let mut site = site();
        let data = format!("PostForm[text]=secret&PostForm[expiration]={expiry}");
        let reply = send(&mut site, NOW, Some("Ann"), "POST", "/", &data);
        let path = reply.header("Location").unwrap();
        let time = NOW + lifetime;
        assert_eq!(
            body(send(
                &mut site,
                time - 1,
                None,
                "GET",
                &format!("/raw{path}"),
                ""
            )),
            "secret"
        );
        assert_eq!(
            send(&mut site, time, Some("Ann"), "GET", path, "").status,
            404
        );
        assert_eq!(site.archive(time).count(), 0);
        assert_eq!(site.pastes()[0].expires(), Some(time));
        assert_eq!(&*site.pastes()[0].draft.text, "secret");
    }
}

#[test]
fn an_invalid_seed_or_change_is_rejected_without_overwriting_anything() {
    let start = start();
    let mut invalid = start.clone();
    invalid.users[1]
        .developer_key
        .clone_from(&start.users[0].developer_key);
    assert_eq!(Pastes::new(invalid), Err(Error::DeveloperKey));
    let mut site = Pastes::new(start).unwrap();
    let before = site.clone();
    let action = Action::Create {
        key: "test".into(),
        paste: Draft::default(),
        developer: None,
    };
    assert_eq!(site.act(Some("Ann"), NOW, action), Err(Error::Empty));
    assert_eq!(site, before);
    assert!(serde_json::from_str::<Start>(r#"{"pasts":[]}"#).is_err());
}

#[test]
fn editing_preserves_the_deadline_until_the_author_selects_a_different_expiration() {
    let mut site = site();
    let submit = |site: &mut Pastes, time, path: &str, text, expiry| {
        send(
            site,
            time,
            Some("Ann"),
            "POST",
            path,
            &format!("PostForm[text]={text}&PostForm[expiration]={expiry}"),
        )
    };
    let reply = submit(&mut site, NOW, "/", "first", "1H");
    let path = format!("/edit{}", reply.header("Location").unwrap());
    assert_eq!(
        submit(&mut site, NOW + 60, &path, "second", "1H").status,
        303
    );
    assert_eq!(site.pastes()[0].expires(), Some(NOW + 3600));
    assert_eq!(
        submit(&mut site, NOW + 120, &path, "last", "10M").status,
        303
    );
    assert_eq!(site.pastes()[0].expires(), Some(NOW + 720));
    assert_eq!(
        submit(&mut site, NOW + 720, &path, "too late", "N").status,
        404
    );
    assert_eq!(&*site.pastes()[0].draft.text, "last");
    assert_eq!(site.pastes()[0].previous.len(), 2);
}

#[test]
fn copies_take_the_same_next_request_then_change_independently() {
    let mut first = site();
    let create = |s: &mut Pastes, time, text| {
        send(
            s,
            time,
            Some("Ann"),
            "POST",
            "/",
            &format!("PostForm[text]={text}"),
        )
    };
    let reply = create(&mut first, NOW, "earlier");
    assert_eq!(reply.status, 303);
    let mut second = first.clone();
    let a = create(&mut first, NOW + 1, "again");
    let b = create(&mut second, NOW + 1, "again");
    assert_eq!(a.status, 303);
    assert_eq!((a.status, a.headers, a.body), (b.status, b.headers, b.body));
    assert_eq!(first, second);

    let key = first.pastes()[0].key.clone();
    first
        .act(Some("Ann"), NOW + 2, Action::Delete { key: key.clone() })
        .unwrap();
    assert_eq!(first.paste(&key).unwrap().deleted, Some(NOW + 2));
    assert_eq!(second.paste(&key).unwrap().deleted, None);
}
