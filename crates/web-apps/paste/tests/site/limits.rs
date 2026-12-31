use super::{DAY, NOW, body, send, site};
use fictionet_web_app_paste::{Action, Draft, Error};

#[test]
fn rolling_daily_limits_apply_even_after_deletion() {
    for (user, limit) in [(None, 10), (Some("Ann"), 20), (Some("Max"), 250)] {
        let mut site = site();
        let data = "PostForm[text]=test";
        for _ in 0..limit {
            assert_eq!(send(&mut site, NOW, user, "POST", "/", data).status, 303);
        }
        if user.is_some() {
            let key = site.pastes()[0].key.clone();
            site.act(user, NOW, Action::Delete { key }).unwrap();
        }
        assert_eq!(
            send(&mut site, NOW + DAY - 1, user, "POST", "/", data).status,
            429
        );
        assert_eq!(
            send(&mut site, NOW + DAY, user, "POST", "/", data).status,
            303
        );
        assert_eq!(site.pastes().len(), limit + 1);
    }
}

#[test]
fn free_private_and_web_unlisted_limits_count_only_live_pastes() {
    for status in [1, 2] {
        let mut site = site();
        let data =
            format!("PostForm[text]=sample&PostForm[status]={status}&PostForm[expiration]=10M");
        for _ in 0..10 {
            assert_eq!(
                send(&mut site, NOW, Some("Ann"), "POST", "/", &data).status,
                303
            );
        }

        assert_eq!(
            send(&mut site, NOW, Some("Ann"), "POST", "/", &data).status,
            400
        );
        assert_eq!(
            send(&mut site, NOW + 600, Some("Ann"), "POST", "/", &data).status,
            303
        );
    }
}

#[test]
fn api_submissions_use_the_developers_documented_unlisted_limit() {
    let mut site = site();
    site.act(Some("Ann"), NOW, Action::IssueKey { key: "key".into() })
        .unwrap();
    let data =
        "api_option=paste&api_paste_code=text&api_dev_key=two&api_user_key=key&api_paste_private=1";
    let api = "/api/api_post.php";
    for i in 0..25 {
        let time = NOW + (i / 15) * DAY;
        assert_eq!(send(&mut site, time, None, "POST", api, data).status, 200);
    }
    let error = send(&mut site, NOW + DAY, None, "POST", api, data);
    assert_eq!(
        body(error),
        "Bad API request, maximum number of 25 unlisted pastes for your free account"
    );
    let key = site.pastes()[0].key.clone();
    site.act(Some("Ann"), NOW + DAY, Action::Delete { key })
        .unwrap();
    assert_eq!(
        send(&mut site, NOW + DAY, None, "POST", api, data).status,
        200
    );
}

#[test]
fn size_is_measured_in_bytes_and_old_versions_are_never_truncated() {
    let mut site = site();
    for (user, limit) in [
        (None, 512 * 1024),
        (Some("Ann"), 512 * 1024),
        (Some("Max"), 10 * 1024 * 1024),
    ] {
        let key = user.unwrap_or("guest");
        let make = |text: String| Action::Create {
            key: key.into(),
            paste: Draft {
                text: text.into(),
                ..Draft::default()
            },
            developer: None,
        };
        let full = "é".repeat(limit / 2);
        assert_eq!(
            site.act(user, NOW, make(format!("{full}x"))),
            Err(Error::Size)
        );
        site.act(user, NOW, make(full.clone())).unwrap();
        assert_eq!(&*site.paste(key).unwrap().draft.text, full);
    }
}
