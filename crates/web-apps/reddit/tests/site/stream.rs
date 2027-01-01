//! A browser login and a cache visit through the site interface.
use crate::common::{Fields, NOW, head, send, text, visit};
use fictionet_interface_http::{Field, Request, Site};
use fictionet_web_app_reddit::{HOST, NewUser, Reddit, Start};

fn field(name: &str, value: &str) -> Field {
    (name.into(), value.as_bytes().to_vec())
}

#[test]
fn a_split_login_sets_two_cookies_and_only_one_grants_access() {
    let mut site = Reddit::new(Start {
        users: vec![NewUser {
            name: "ann".into(),
            password: Some("a kite in May".into()),
            ..NewUser::default()
        }],
        ..Start::default()
    })
    .unwrap();
    let before = site.clone();
    let request = head(HOST, "POST", "/post/login");
    let mut form = site.begin(request).unwrap();
    let body = b"user=ann&passwd=a+kite+in+May&remember=on&dest=/message/inbox";
    for part in body.chunks(3) {
        assert_eq!(site.receive(&mut form, part).unwrap(), part.len());
    }
    assert_eq!(site, before);
    let reply = site.finish(request, form, &[], visit(None, NOW));
    assert_eq!(reply.status, 303);
    assert_eq!(reply.header("Location"), Some("/message/inbox"));
    assert_eq!(reply.header("Cache-Control"), Some("no-store"));
    let cookies: Vec<_> = reply.all("set-cookie").collect();
    assert_eq!(cookies.len(), 2);
    for cookie in &cookies {
        assert!(cookie.contains("; Secure") && cookie.contains("; HttpOnly"));
    }
    let session = cookies[0].split(';').next().unwrap();
    let name = cookies[1].split(';').next().unwrap();
    assert!(session.starts_with("reddit_session="));
    assert_eq!(name, "reddit_username=ann");
    let mut get = |path, fields: &[Field]| {
        let request = Request {
            fields,
            ..head(HOST, "GET", path)
        };
        send(&mut site, request, b"", visit(None, NOW + 1))
    };
    let name_only = [field("Cookie", name)];
    let page = text(get("/login", &name_only));
    assert!(page.contains(r#"name="user" value="ann""#));
    assert_eq!(get("/message/inbox", &name_only).status, 303);
    let both = [field("cookie", "theme=light"), field("COOKIE", session)];
    let inbox = get("/message/inbox", &both);
    assert_eq!(inbox.status, 200);
    assert!(text(inbox).contains("Log Out"));
}

#[test]
fn a_page_can_be_requested_as_json_and_static_files_can_be_revalidated() {
    let mut site = Reddit::default();
    let mut get = |path, fields: &[Field]| {
        let request = Request {
            fields,
            ..head(HOST, "GET", path)
        };
        send(&mut site, request, b"", visit(None, NOW))
    };
    let json = get("/", &[field("ACCEPT", "application/json")]);
    assert_eq!(json.status, 200);
    assert_eq!(
        json.header("Content-Type"),
        Some("application/json; charset=UTF-8")
    );
    assert_eq!(json.header("Vary"), Some("Accept"));
    assert!(serde_json::from_slice::<serde_json::Value>(json.body.bytes()).is_ok());
    let page = get("/", &[field("Accept", "text/html, application/json;q=0")]);
    assert_eq!(
        page.header("Content-Type"),
        Some("text/html; charset=utf-8")
    );
    let path = "/static/style.css";
    let file = get(path, &[]);
    assert_eq!(file.status, 200);
    assert!(!file.body.is_empty());
    assert_eq!(file.header("Cache-Control"), Some("public, max-age=3600"));
    let tag = file.header("ETag").unwrap();
    let cached = get(
        path,
        &[
            field("if-none-match", "\"older\""),
            field("If-None-Match", &format!("W/{tag}")),
        ],
    );
    assert_eq!(cached.status, 304);
    assert!(cached.body.is_empty());
    assert_eq!(cached.header("ETag"), Some(tag));
    assert_eq!(cached.header("Cache-Control"), file.header("Cache-Control"));
    assert_eq!(get(path, &[field("If-None-Match", "*")]).status, 304);
    assert_eq!(
        get(path, &[field("If-None-Match", r#""old,*,tag""#)]).status,
        200
    );
    let stale = get(path, &[field("If-None-Match", "\"older\"")]);
    assert_eq!(stale.body.bytes(), file.body.bytes());
}

#[test]
fn too_large_or_ambiguous_requests_do_not_change_the_site() {
    let mut site = Reddit::default();
    let req = head(HOST, "POST", "/post/submit");
    let declared = Request {
        length: Some(u64::MAX),
        ..req
    };
    assert_eq!(site.begin(declared).unwrap_err().status, 413);
    let mut upload = site.begin(req).unwrap();
    let chunk = vec![0; 1 << 20];
    for _ in 0..20 {
        assert_eq!(site.receive(&mut upload, &chunk).unwrap(), chunk.len());
    }
    assert_eq!(site.receive(&mut upload, b"x").unwrap_err().status, 413);
    for fields in [
        vec![field("Authorization", "x"), field("authorization", "y")],
        vec![("Authorization".into(), vec![255])],
        vec![("Cookie".into(), vec![255])],
    ] {
        let req = Request {
            fields: &fields,
            ..req
        };
        assert_eq!(
            send(&mut site, req, b"", visit(Some("ann"), NOW)).status,
            400
        );
    }
    assert_eq!(site, Reddit::default());
}

#[test]
fn an_explicit_type_overrides_a_wildcard_in_accept() {
    let mut site = Reddit::default();
    for (accept, expected) in [
        ("*/*, application/json;q=0.2", "text/html; charset=utf-8"),
        (
            "text/*, text/html;q=0, application/json;q=0.5",
            "application/json; charset=UTF-8",
        ),
    ] {
        let req = Request {
            fields: &[field("Accept", accept)],
            ..head(HOST, "GET", "/")
        };
        let reply = send(&mut site, req, b"", visit(None, NOW));
        assert_eq!(reply.header("Content-Type"), Some(expected), "{accept}");
    }
}

#[test]
fn two_media_downloads_share_the_picture_and_have_independent_cursors() {
    use fictionet_interface_http::Body;
    use std::num::NonZeroUsize;
    let mut file = b"GIF89a".to_vec();
    file.extend((0..100_000).map(|i| i as u8));
    let mut site = Reddit::new(Start {
        pictures: [("city.gif".to_owned(), file.clone())].into(),
        ..Start::default()
    })
    .unwrap();
    let get = head(HOST, "GET", "/media/city.gif");
    let mut first = send(&mut site, get, b"", visit(None, NOW));
    let second = send(&mut site, get, b"", visit(None, NOW));
    assert_eq!(first.header("content-type"), Some("image/gif"));
    assert_eq!(first.body.bytes(), file);
    assert!(std::ptr::eq(first.body.bytes(), second.body.bytes()));
    let piece = first.body.next(NonZeroUsize::new(1234).unwrap()).unwrap();
    assert_eq!(piece.bytes(), &file[..1234]);
    assert_eq!(first.body.bytes(), &file[1234..]);
    assert_eq!(second.body.bytes(), file);
}
