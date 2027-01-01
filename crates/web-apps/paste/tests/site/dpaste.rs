use super::{DAY, NOW, body, get, site};
use fictionet_web_app_common::Request;
use fictionet_web_app_paste::{DPASTE, Pastes};

#[test]
fn dpaste_accepts_anonymous_posts_and_expires_links_at_the_exact_second() {
    let mut site = Pastes::default();
    let mut request = Request {
        host: DPASTE,
        time: 0,
        method: "POST",
        path: "/api/v2/",
        body: b"content=++a%2Bb%0A&title=test&syntax=js&expiry_days=10",
        ..Request::default()
    };
    let reply = site.answer(&request);
    assert_eq!(reply.status, 201);
    assert_eq!(
        reply.header("Expires"),
        Some("Sun, 11 Jan 1970 00:00:00 GMT")
    );
    let url = reply.header("Location").unwrap().to_owned();
    assert_eq!(body(reply), url);
    let key = url.strip_prefix("https://dpaste.com/").unwrap();
    assert_eq!(key.len(), 9);
    assert!(
        key.chars()
            .all(|c| "23456789ABCDEFGHJKLMNPQRSTUVWXYZ".contains(c))
    );
    let path = format!("/{}.txt", key.to_lowercase());
    request.method = "GET";
    request.path = &path;
    request.time = 10 * DAY - 1;
    assert_eq!(body(site.answer(&request)), "  a+b\n");
    request.time += 1;
    assert_eq!(site.answer(&request).status, 404);
    assert_eq!(&*site.items()[key].post.content, "  a+b\n");
}

#[test]
fn only_the_dpaster_with_the_matching_bearer_token_can_delete() {
    let mut site = site();
    let mut request = Request {
        host: DPASTE,
        time: NOW,
        method: "POST",
        path: "/api/v2/",
        authorization: "Bearer one",
        body: b"content=here",
        ..Request::default()
    };
    let url = body(site.answer(&request));
    let id = url.strip_prefix("https://dpaste.com/").unwrap();
    let path = format!("/api/delete/{id}");
    assert_eq!(get(&mut site, None, &format!("/{id}")).status, 404);
    request.method = "DELETE";
    request.path = &path;
    for auth in ["", "Bearer two"] {
        request.authorization = auth;
        assert_eq!(site.answer(&request).status, 403);
    }
    request.time += 10;
    request.authorization = "bearer one";
    let reply = site.answer(&request);
    assert_eq!(reply.status, 204);
    assert_eq!(reply.body, b"");
    assert_eq!(site.answer(&request).status, 404);
    assert_eq!(site.items()[id].deleted, Some(NOW + 10));
    assert_eq!(&*site.items()[id].post.content, "here");
    assert_eq!(site.events()[1].user.as_deref(), Some("Q"));
}

#[test]
fn a_bad_token_or_invalid_expiry_does_not_make_a_post() {
    let mut site = site();
    let mut req = Request {
        host: DPASTE,
        time: NOW,
        method: "POST",
        path: "/api/v2/",
        authorization: "Bearer unknown",
        body: b"content=hello",
        ..Request::default()
    };
    assert_eq!(site.answer(&req).status, 401);
    req.authorization = "";
    for field in [
        "content=",
        "content=x&expiry_days=0",
        "content=x&expiry_days=366",
        "content=x&expiry_days=abc",
    ] {
        req.body = field.as_bytes();
        assert_eq!(site.answer(&req).status, 400);
    }
    assert!(site.items().is_empty());
    assert_eq!(site.events(), []);
}

#[test]
fn dpaste_browser_form_redirects_to_item_and_preserves_leading_newline() {
    let mut site = Pastes::default();
    let home = body(site.answer(&Request {
        host: DPASTE,
        time: NOW,
        method: "GET",
        path: "/",
        ..Request::default()
    }));
    assert!(home.contains(r#"<form method="post" action="/">"#));
    assert!(home.contains(r#"<label for="content">"#));

    let reply = site.answer(&Request {
        host: DPASTE,
        time: NOW,
        method: "POST",
        path: "/",
        body: b"content=%0Ahello&title=Note&syntax=text&expiry_days=2",
        ..Request::default()
    });
    assert_eq!(reply.status, 303);
    let location = reply.header("Location").unwrap().to_owned();
    assert!(location.starts_with('/') && location.len() == 10);

    let html = body(site.answer(&Request {
        host: DPASTE,
        time: NOW,
        method: "GET",
        path: &location,
        ..Request::default()
    }));
    assert!(html.contains("<pre>\n\nhello</pre>"));
    let raw = body(site.answer(&Request {
        host: DPASTE,
        time: NOW,
        method: "GET",
        path: &format!("{location}.txt"),
        ..Request::default()
    }));
    assert_eq!(raw, "\nhello");
}
