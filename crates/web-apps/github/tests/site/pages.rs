//! Browser requests and API requests share an event history.

use super::{Headers, Reply, Request, exchange, head, visit};
use super::{replay, site};
use fictionet_web_app_github::{API, GitHub, HOST};

fn request(site: &mut GitHub, cookie: &str, path: &str, body: &str) -> Reply {
    let method = if body.is_empty() { "GET" } else { "POST" };
    let fields = [("Cookie".into(), cookie.into())];
    let request = Request {
        fields: &fields,
        ..head(HOST, method, path)
    };
    exchange(site, request, body.as_bytes(), visit(None, 12))
}

#[test]
fn a_browser_signs_up_posts_and_signs_out() {
    let mut s = site();
    let enter = request(&mut s, "", "/signup", "login=dana&password=night+walk");
    assert_eq!(enter.status, 303);
    let cookie = enter
        .header("Set-Cookie")
        .unwrap()
        .split(';')
        .next()
        .unwrap();
    let submit = request(
        &mut s,
        cookie,
        "/ann/book/issues/new",
        "title=Read+this&body=%3Cscript%3Ealert%281%29",
    );
    let path = submit.header("Location").unwrap();
    assert_eq!(path, "/ann/book/issues/1");
    let reply = request(&mut s, cookie, path, "do=comment&body=first");
    assert_eq!(reply.status, 303);
    let html = String::from_utf8(request(&mut s, cookie, path, "").body.bytes().to_vec()).unwrap();
    assert!(html.contains("&lt;script&gt;alert(1)"));
    assert!(!html.contains("<script>"));
    assert!(html.contains("first"));
    let api = exchange(
        &mut s,
        head(API, "GET", "/repos/ann/book/issues/1/comments"),
        &[],
        visit(None, 0),
    );
    let list: serde_json::Value = serde_json::from_slice(api.body.bytes()).unwrap();
    assert_eq!(list[0]["user"]["login"], "dana");
    assert_eq!(
        request(&mut s, cookie, "/logout", "logout=true").status,
        303
    );
    let attempt = request(&mut s, cookie, path, "do=comment&body=second");
    assert_eq!(attempt.header("Location"), Some("/login"));
    assert_eq!(
        s.repository("ann/book")
            .unwrap()
            .issue(1)
            .unwrap()
            .comments
            .len(),
        1
    );
    replay(&s);
}

#[test]
fn the_sample_loads_and_repository_tabs_are_readable() {
    let start = serde_json::from_str(include_str!("../../examples/start.json")).unwrap();
    let mut s = GitHub::new(start).unwrap();
    for suffix in [
        "",
        "/issues",
        "/issues/1",
        "/pulls",
        "/branches",
        "/releases",
        "/tags",
        "/actions",
        "/commits/main",
        "/blob/main/README.md",
        "/labels",
        "/milestones",
    ] {
        let path = format!("/maya/field-notes{suffix}");
        let reply = request(&mut s, "", &path, "");
        assert_eq!(reply.status, 200, "{suffix}");
        assert!(
            reply
                .header("Content-Type")
                .unwrap()
                .starts_with("text/html")
        );
    }
}

#[test]
fn a_stale_file_form_cannot_replace_a_newer_edit() {
    let mut s = site();
    let repo = "ann/book";
    let file = "README.md";
    let id = |site: &GitHub| {
        let git = &site.repository(repo).unwrap().git;
        git.files(git.resolve("main").unwrap()).unwrap()[file].id
    };
    let commit = |site: &mut GitHub, verb, sha, text| {
        exchange(
            site,
            head(HOST, "POST", &format!("/{repo}/{verb}/main/{file}")),
            format!("message=Edit&sha={sha}&content={text}").as_bytes(),
            visit(Some("bob"), 100),
        )
        .status
    };
    let old = id(&s);
    assert_eq!(commit(&mut s, "edit", old, "+revision%0D%0A"), 303);
    let new = id(&s);
    assert_ne!(new, old);
    assert_eq!(commit(&mut s, "edit", old, "outdated"), 409);
    assert_eq!(commit(&mut s, "delete", old, ""), 409);
    assert_eq!(id(&s), new);
    assert_eq!(commit(&mut s, "delete", new, ""), 303);
    assert_eq!(
        request(&mut s, "", "/ann/book/blob/main/README.md", "").status,
        404
    );
    let git = &s.repository(repo).unwrap().git;
    assert_eq!(&*git.object(new).unwrap().data, b" revision\n");
    replay(&s);
}
