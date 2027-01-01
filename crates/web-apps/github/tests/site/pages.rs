//! Browser requests and API requests share an event history.

use super::{Headers, Reply, Request, change, exchange, head, replay, site, visit};
use fictionet_web_app_github::{
    API, Action, Branches, Change, GitHub, HOST, Label, Milestone, NewIssue, NewRepository,
    Release,
    git::{Oid, Update},
};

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

fn page_html(site: &mut GitHub, user: Option<&str>, path: &str) -> (u16, String) {
    let reply = exchange(site, head(HOST, "GET", path), &[], visit(user, 20));
    let html = String::from_utf8(reply.body.bytes().to_vec()).unwrap();
    (reply.status, html)
}

#[test]
fn generated_token_page_uses_the_site_frame() {
    let mut s = site();
    let reply = exchange(
        &mut s,
        head(HOST, "POST", "/settings/tokens"),
        b"repo=on",
        visit(Some("ann"), 20),
    );
    assert_eq!(reply.status, 200);
    assert_eq!(reply.header("Cache-Control"), Some("no-store"));
    let html = String::from_utf8(reply.body.bytes().to_vec()).unwrap();
    assert!(html.starts_with("<!doctype html>"));
    assert!(html.contains("/assets/github.css"));
    assert!(html.contains("ghp_"));
}

#[test]
fn logged_out_creation_pages_redirect_to_login() {
    let mut s = site();
    for path in [
        "/organizations/new",
        "/ann/book/issues/new",
        "/ann/book/compare",
    ] {
        let reply = request(&mut s, "", path, "");
        assert_eq!(reply.status, 303, "{path}");
        assert_eq!(reply.header("Location"), Some("/login"), "{path}");
    }
}

#[test]
fn code_search_encodes_special_characters_in_blob_links() {
    let mut s = site();
    s.act(
        "ann",
        10,
        change(Change::Commit {
            branch: "main".into(),
            files: [("notes #1.md".into(), Some(b"needleword\n".to_vec()))].into(),
            message: "Add file with hash".into(),
        }),
    )
    .unwrap();
    let (status, html) = page_html(&mut s, Some("ann"), "/search?q=needleword");
    assert_eq!(status, 200);
    let href = html
        .split("href=\"")
        .skip(1)
        .map(|rest| rest.split('"').next().unwrap_or_default())
        .find(|link| link.contains("/blob/"))
        .expect("code search link");
    assert!(href.ends_with("/notes%20%231.md"), "got {href}");
    let (blob_status, blob_html) = page_html(&mut s, Some("ann"), href);
    assert_eq!(blob_status, 200);
    assert!(blob_html.contains("needleword"));
}

#[test]
fn nested_directory_parent_link_goes_one_level_up() {
    let mut s = site();
    s.act(
        "ann",
        10,
        change(Change::Commit {
            branch: "main".into(),
            files: [("a/b/c/deep.txt".into(), Some(b"deep\n".to_vec()))].into(),
            message: "Add nested file".into(),
        }),
    )
    .unwrap();
    let (status, deep) = page_html(&mut s, Some("ann"), "/ann/book/tree/main/a/b/c");
    assert_eq!(status, 200);
    assert!(deep.contains("href=\"/ann/book/tree/main/a/b\">..</a>"));
    let (status, top) = page_html(&mut s, Some("ann"), "/ann/book/tree/main/a");
    assert_eq!(status, 200);
    assert!(top.contains("href=\"/ann/book/tree/main\">..</a>"));
}

#[test]
fn slash_branch_works_on_commits_and_new_file_routes() {
    let mut s = site();
    let main = s
        .repository("ann/book")
        .unwrap()
        .git
        .resolve("main")
        .unwrap();
    s.act(
        "ann",
        10,
        change(Change::Ref(Update {
            name: "refs/heads/feature/owl".into(),
            old: Oid::ZERO,
            new: main,
        })),
    )
    .unwrap();
    let (commits_status, _) = page_html(&mut s, Some("ann"), "/ann/book/commits/feature/owl");
    assert_eq!(commits_status, 200);
    let (new_status, new_html) = page_html(&mut s, Some("ann"), "/ann/book/new/feature/owl");
    assert_eq!(new_status, 200);
    assert!(new_html.contains("New file on feature/owl"));
    let post = exchange(
        &mut s,
        head(HOST, "POST", "/ann/book/new/feature/owl"),
        b"path=owl.txt&content=hoot&message=Add+owl",
        visit(Some("ann"), 11),
    );
    assert_eq!(post.status, 303);
}

#[test]
fn add_file_is_hidden_and_rejected_on_tags_and_protected_branches() {
    let mut s = site();
    s.act(
        "ann",
        10,
        change(Change::Release(Release {
            tag_name: "v1.0".into(),
            name: "First".into(),
            ..Release::default()
        })),
    )
    .unwrap();
    s.act(
        "ann",
        11,
        change(Change::Protect {
            branch: "main".into(),
            approvals: Some(1),
        }),
    )
    .unwrap();
    let (tag_status, tag_html) = page_html(&mut s, Some("ann"), "/ann/book/tree/v1.0");
    assert_eq!(tag_status, 200);
    assert!(!tag_html.contains("Add file"));
    let (new_on_tag, _) = page_html(&mut s, Some("ann"), "/ann/book/new/v1.0");
    assert_eq!(new_on_tag, 404);
    let (main_status, main_html) = page_html(&mut s, Some("ann"), "/ann/book");
    assert_eq!(main_status, 200);
    assert!(!main_html.contains("Add file"));
    let (new_on_protected, _) = page_html(&mut s, Some("ann"), "/ann/book/new/main");
    assert_eq!(new_on_protected, 403);
    s.act(
        "ann",
        12,
        Action::Create(NewRepository {
            name: "empty".into(),
            ..NewRepository::default()
        }),
    )
    .unwrap();
    let (empty_status, empty_html) = page_html(&mut s, Some("ann"), "/ann/empty");
    assert_eq!(empty_status, 200);
    assert!(empty_html.contains("Add file"));
    let (new_on_empty, _) = page_html(&mut s, Some("ann"), "/ann/empty/new/main");
    assert_eq!(new_on_empty, 200);
}

#[test]
fn empty_search_renders_a_prompt_page() {
    let mut s = site();
    for path in ["/search", "/search?q=", "/search?q=+++"] {
        let (status, html) = page_html(&mut s, None, path);
        assert_eq!(status, 200, "{path}");
        assert!(html.contains("Search"), "{path}");
    }
}

#[test]
fn styles_keep_green_tool_buttons_readable_and_mobile_menus_inside_viewport() {
    let mut s = site();
    let (_, css) = page_html(&mut s, None, "/assets/github.css");
    assert!(
        css.contains(".tools>a:not(.green)") || css.contains(".tools>a.green"),
        "tools links must not override green button text color"
    );
    assert!(
        css.contains(".tools .menu") && css.contains("left: 0") && css.contains("right: 0"),
        "mobile tool menus must stay inside the tools container width"
    );
}

#[test]
fn gist_form_uses_editor_layout() {
    let mut s = site();
    let (status, html) = page_html(&mut s, Some("ann"), "/gists");
    assert_eq!(status, 200);
    assert!(html.contains("<form method=\"post\" class=\"panel editor\">"));
}

#[test]
fn issue_headings_isolate_title_directionality() {
    let mut s = site();
    s.act(
        "ann",
        10,
        change(Change::Open(NewIssue {
            title: "Owl \u{0645}\u{0631}\u{062d}\u{0628}\u{0627}".into(),
            ..NewIssue::default()
        })),
    )
    .unwrap();
    let (status, html) = page_html(&mut s, Some("ann"), "/ann/book/issues/1");
    assert_eq!(status, 200);
    assert!(html.contains("<h1><bdi>Owl \u{0645}\u{0631}\u{062d}\u{0628}\u{0627}</bdi> <span class=\"muted\">#1</span></h1>"));
}

fn unlabelled_fields(html: &str) -> Vec<String> {
    let main = html
        .split("<main>")
        .nth(1)
        .and_then(|s| s.split("</main>").next())
        .unwrap_or(html);
    let mut missing = Vec::new();
    let mut in_label = 0usize;
    let mut rest = main;
    while let Some(lt) = rest.find('<') {
        rest = &rest[lt + 1..];
        let Some(gt) = rest.find('>') else {
            break;
        };
        let tag = &rest[..gt];
        rest = &rest[gt + 1..];
        if tag.starts_with("label") && (tag.len() == 5 || tag.as_bytes()[5].is_ascii_whitespace()) {
            in_label += 1;
        } else if tag.starts_with("/label") {
            in_label = in_label.saturating_sub(1);
        } else if (tag.starts_with("input ")
            || tag.starts_with("textarea ")
            || tag.starts_with("select "))
            && !tag.contains("type=\"hidden\"")
            && in_label == 0
        {
            missing.push(tag.to_string());
        }
    }
    missing
}

fn add_discussion(s: &mut GitHub) {
    let mut step = |who, t, c| s.act(who, t, change(c)).unwrap();
    step(
        "ann",
        12,
        Change::Label(Label {
            name: "bug".into(),
            color: "d73a4a".into(),
            description: "Broken".into(),
        }),
    );
    step(
        "ann",
        13,
        Change::Milestone(Milestone {
            title: "v1".into(),
            description: "First".into(),
            closed: false,
        }),
    );
    step(
        "bob",
        14,
        Change::Open(NewIssue {
            title: "Need notes".into(),
            body: "Body".into(),
            ..NewIssue::default()
        }),
    );
    step(
        "ann",
        15,
        Change::Comment {
            number: 1,
            body: "Noted".into(),
            line: None,
        },
    );
    step(
        "bob",
        16,
        Change::Open(NewIssue {
            title: "Add notes".into(),
            body: "PR body".into(),
            pull: Some(Branches {
                base: "main".into(),
                head: "topic".into(),
                fork: None,
            }),
            ..NewIssue::default()
        }),
    );
}

fn populated_site() -> (GitHub, String) {
    let mut s = site();
    let main = s
        .repository("ann/book")
        .unwrap()
        .git
        .resolve("main")
        .unwrap();
    s.act(
        "ann",
        10,
        change(Change::Ref(Update {
            name: "refs/heads/topic".into(),
            old: Oid::ZERO,
            new: main,
        })),
    )
    .unwrap();
    s.act(
        "bob",
        11,
        change(Change::Commit {
            branch: "topic".into(),
            files: [("README.md".into(), Some(b"# book\n\nMore.\n".to_vec()))].into(),
            message: "Expand readme".into(),
        }),
    )
    .unwrap();
    add_discussion(&mut s);
    let gist_id = s
        .act(
            "ann",
            20,
            Action::Gist {
                id: None,
                public: true,
                description: "Note".into(),
                files: [("a.txt".into(), "hello".into())].into(),
            },
        )
        .unwrap();
    (s, format!("/gists/{gist_id:032x}"))
}

#[test]
fn every_visible_form_field_has_a_label() {
    let (mut s, gist_path) = populated_site();
    for path in [
        "/login",
        "/signup",
        "/new",
        "/organizations/new",
        "/settings/profile",
        "/settings/tokens",
        "/gists",
        &gist_path,
        "/ann/book",
        "/ann/book/new/main",
        "/ann/book/edit/main/README.md",
        "/ann/book/branches",
        "/ann/book/releases",
        "/ann/book/labels",
        "/ann/book/milestones",
        "/ann/book/settings",
        "/ann/book/issues/new",
        "/ann/book/issues/1",
        "/ann/book/compare",
        "/ann/book/pull/2",
        "/ann/book/pull/2/files",
    ] {
        let (status, html) = page_html(&mut s, Some("ann"), path);
        assert_eq!(status, 200, "{path}");
        let missing = unlabelled_fields(&html);
        assert!(missing.is_empty(), "{path} unlabelled: {missing:?}");
    }
}

#[test]
fn repeated_reaction_submissions_redirect_cleanly() {
    let mut s = site();
    s.act(
        "ann",
        10,
        change(Change::Open(NewIssue {
            title: "React test".into(),
            ..NewIssue::default()
        })),
    )
    .unwrap();
    for body in [
        "do=react&reaction=rocket&remove=false",
        "do=react&reaction=rocket&remove=false",
        "do=react&reaction=rocket&remove=true",
        "do=react&reaction=rocket&remove=true",
    ] {
        let reply = exchange(
            &mut s,
            head(HOST, "POST", "/ann/book/issues/1"),
            body.as_bytes(),
            visit(Some("ann"), 11),
        );
        assert_eq!(reply.status, 303, "{body}");
        assert_eq!(reply.header("Location"), Some("/ann/book/issues/1"));
    }
}
