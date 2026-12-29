//! The pages that a community writes together.

use crate::common::{NOW, ask, comes_back, text, user};
use fictionet_web_app_reddit::{API, HOST, NewCommunity, NewWikiPage, Reddit, Start, WikiMode};
use serde_json::{Value, json};

/// A start where ann made r/kites, whose wiki has one page.
fn start() -> Start {
    Start {
        users: ["ann", "bob", "cy"].map(user).into(),
        communities: vec![NewCommunity {
            name: "kites".into(),
            title: "Kites".into(),
            creator: "ann".into(),
            hours_ago: 8.0,
            wiki: vec![NewWikiPage {
                name: "index".into(),
                author: "ann".into(),
                text: "# Welcome\n\nRead **this** <first>.".into(),
                hours_ago: 2.0,
            }],
            ..NewCommunity::default()
        }],
        ..Start::default()
    }
}

struct Site(Reddit);

impl Site {
    fn new() -> Self {
        Self(Reddit::new(start()).unwrap())
    }

    fn ask(&mut self, user: &str, host: &str, line: [&str; 3]) -> (u16, String) {
        let [method, path, body] = line;
        let reply = ask(&mut self.0, user, [host, method, path, body]);
        (reply.status, text(reply))
    }

    fn get(&mut self, user: &str, path: &str) -> (u16, Value) {
        let (status, body) = self.ask(user, API, ["GET", path, ""]);
        (status, serde_json::from_str(&body).unwrap())
    }

    fn post(&mut self, user: &str, path: &str, body: &str) -> (u16, Value) {
        let path = format!("/r/kites/{path}");
        let (status, body) = self.ask(user, API, ["POST", &path, body]);
        (status, serde_json::from_str(&body).unwrap())
    }

    fn page(&mut self, user: &str, path: &str) -> (u16, String) {
        self.ask(user, HOST, ["GET", &format!("/r/kites/wiki/{path}"), ""])
    }
}

#[test]
fn a_page_is_read_as_on_reddit() {
    let mut site = Site::new();
    let (status, page) = site.get("bob", "/r/Kites/wiki/index?raw_json=1");
    assert_eq!((status, &page["kind"]), (200, &json!("wikipage")));
    let data = &page["data"];
    assert_eq!(data["content_md"], "# Welcome\n\nRead **this** <first>.");
    let html = data["content_html"].as_str().unwrap();
    assert!(html.contains("<div class=\"md wiki\">") && html.contains("<strong>this</strong>"));
    assert!(html.contains("&lt;first&gt;"));
    assert_eq!(
        (&data["may_revise"], &data["reason"]),
        (&json!(false), &Value::Null)
    );
    assert_eq!(data["revision_date"], NOW - 7_200);
    assert_eq!(data["revision_by"]["data"]["name"], "ann");
    // A name in any case, and none for the first.
    for path in ["INDEX", "", "index/"] {
        assert_eq!(site.get("bob", &format!("/r/kites/wiki/{path}")).0, 200);
    }
    for (path, status, reason) in [
        ("/r/kites/wiki/%5CA", 400, "INVALID_PAGE_NAME"),
        ("/r/kites/wiki/gone", 404, "PAGE_NOT_CREATED"),
    ] {
        let (got, answer) = site.get("bob", path);
        assert_eq!((got, answer["reason"].as_str()), (status, Some(reason)));
    }
    let (_, page) = site.page("bob", "");
    assert!(page.contains("<strong>this</strong>") && page.contains("Last revised by"));
    let (_, page) = site.ask("bob", HOST, ["GET", "/r/kites/", ""]);
    assert!(page.contains("href=\"/r/kites/wiki/\""));
}

#[test]
fn a_page_keeps_all_that_it_was() {
    let mut site = Site::new();
    let edit = "page=Guides/Knots&content=one&reason=new";
    assert_eq!(site.post("ann", "api/wiki/edit", edit), (200, json!({})));
    site.post("ann", "api/wiki/edit", "page=guides/knots&content=two");
    // The same once more is no change.
    site.post("ann", "api/wiki/edit", "page=guides/knots&content=two");
    let (_, list) = site.get("bob", "/r/kites/wiki/revisions/guides/knots");
    let children = list["data"]["children"].as_array().unwrap();
    assert_eq!(children.len(), 2);
    assert_eq!(children[1]["reason"], "new");
    assert_eq!(children[1]["author"]["data"]["name"], "ann");
    assert_eq!(children[1]["page"], "guides/knots");
    let first = children[1]["id"].as_str().unwrap().to_owned();
    let path = format!("/r/kites/wiki/guides/knots?v={first}");
    assert_eq!(site.get("bob", &path).1["data"]["content_md"], "one");

    // Page by page, as PRAW asks for them.
    let (_, all) = site.get("bob", "/r/kites/wiki/revisions/?limit=2");
    let after = all["data"]["after"].as_str().unwrap();
    assert!(after.starts_with("WikiRevision_"));
    let (_, rest) = site.get(
        "bob",
        &format!("/r/kites/wiki/revisions?limit=2&after={after}"),
    );
    assert_eq!(rest["data"]["children"][0]["page"], "index");
    assert_eq!(rest["data"]["after"], Value::Null);

    let revert = format!("page=guides/knots&revision={first}");
    assert_eq!(site.post("bob", "api/wiki/revert", &revert).0, 403);
    assert_eq!(site.post("ann", "api/wiki/revert", &revert).0, 200);
    let (_, page) = site.get("bob", "/r/kites/wiki/guides/knots");
    assert_eq!(page["data"]["content_md"], "one");
    let (_, names) = site.get("bob", "/r/kites/wiki/pages/");
    assert_eq!(names["data"], json!(["guides/knots", "index"]));
    let wrong = "page=guides/knots&revision=1";
    assert_eq!(site.post("ann", "api/wiki/revert", wrong).0, 404);
}

/// Two who edit at once do not write over each other.
#[test]
fn who_edits_an_old_revision_is_told_what_is_new() {
    let mut site = Site::new();
    site.0.act("ann", NOW, admits("bob")).unwrap();
    let id = site.get("ann", "/r/kites/wiki/index").1["data"]["revision_id"].clone();
    let form = |text: &str| {
        format!(
            "page=index&content={text}&previous={}",
            id.as_str().unwrap()
        )
    };
    assert_eq!(site.post("bob", "api/wiki/edit", &form("bobs")).0, 200);
    let (status, told) = site.post("ann", "api/wiki/edit", &form("anns"));
    assert_eq!((status, &told["reason"]), (409, &json!("EDIT_CONFLICT")));
    assert_eq!(told["newcontent"], "bobs");
    let next = format!(
        "page=index&content=both&previous={}",
        told["newrevision"].as_str().unwrap()
    );
    assert_eq!(site.post("ann", "api/wiki/edit", &next).0, 200);
    // The form in the browser says it too.
    let form = format!("r=kites&{}", form("late"));
    assert_eq!(
        site.ask("ann", HOST, ["POST", "/post/wiki/edit", &form]).0,
        409
    );
}

fn admits(user: &str) -> fictionet_web_app_reddit::Action {
    fictionet_web_app_reddit::Action::Wiki {
        community: "kites".into(),
        change: fictionet_web_app_reddit::WikiChange::Contributor {
            user: user.into(),
            allowed: true,
        },
    }
}

#[test]
fn who_can_write_a_page_is_up_to_the_moderators() {
    let mut site = Site::new();
    let edits = |site: &mut Site, user: &str, page: &str| {
        let n = site.0.events().len();
        let body = format!("page={page}&content=text{n}");
        let (status, answer) = site.post(user, "api/wiki/edit", &body);
        assert!(
            status == 200 || answer["reason"] == "MAY_NOT_REVISE",
            "{answer}"
        );
        let (_, shown) = site.get(user, &format!("/r/kites/wiki/{page}"));
        assert_eq!(shown["data"]["may_revise"] == true, status == 200);
        status == 200
    };
    assert!(!edits(&mut site, "bob", "index"));
    let done = site.post("ann", "api/friend", "type=wikicontributor&name=bob");
    assert_eq!(done, (200, json!({"json": {"errors": []}})));
    assert!(edits(&mut site, "bob", "index") && !edits(&mut site, "cy", "index"));
    let (_, list) = site.get("ann", "/r/kites/about/wikicontributors/");
    assert_eq!(list["data"]["children"][0]["name"], "bob");
    assert_eq!(list["data"]["children"][0]["date"], NOW as f64);

    // One page for one more.
    let one = "page=index&username=cy";
    assert_eq!(
        site.post("ann", "api/wiki/alloweditor/add", one),
        (200, json!({}))
    );
    assert!(edits(&mut site, "cy", "index") && !edits(&mut site, "cy", "other"));
    let level = "permlevel=1&listed=False";
    let (_, settings) = site.post("ann", "wiki/settings/index", level);
    assert_eq!(settings["kind"], "wikipagesettings");
    assert_eq!(
        (&settings["data"]["permlevel"], &settings["data"]["listed"]),
        (&json!(1), &json!(false))
    );
    assert_eq!(settings["data"]["editors"][0]["data"]["name"], "cy");
    assert!(edits(&mut site, "cy", "index") && !edits(&mut site, "bob", "index"));
    assert_eq!(site.get("cy", "/r/kites/wiki/pages").1["data"], json!([]));
    assert_eq!(site.get("cy", "/r/kites/wiki/settings/index").0, 403);
    assert_eq!(site.post("cy", "wiki/settings/index", level).0, 403);

    // Not even to read.
    site.post("ann", "wiki/settings/index", "permlevel=2&listed=True");
    assert_eq!(site.get("cy", "/r/kites/wiki/index").0, 403);
    assert_eq!(site.page("cy", "index").0, 403);
    assert_eq!(
        site.get("cy", "/r/kites/wiki/revisions").1["data"]["children"],
        json!([])
    );

    // Everybody, but for whom the moderators ban from it.
    site.post("ann", "wiki/settings/index", "permlevel=0&listed=True");
    let id = site.0.community("kites").unwrap().id;
    let anyone = format!("sr={id}&wikimode=anyone");
    site.post("ann", "api/site_admin", &anyone);
    assert_eq!(
        site.0.community("kites").unwrap().wiki.mode,
        WikiMode::Anyone
    );
    assert!(edits(&mut site, "cy", "new_page"));
    site.post("ann", "api/friend", "type=wikibanned&name=cy");
    assert!(!edits(&mut site, "cy", "new_page"));

    site.post(
        "ann",
        "api/site_admin",
        &format!("sr={id}&wikimode=disabled"),
    );
    let (status, told) = site.get("bob", "/r/kites/wiki/index");
    assert_eq!((status, &told["reason"]), (403, &json!("WIKI_DISABLED")));
    assert_eq!(site.get("ann", "/r/kites/wiki/index").0, 200);

    comes_back(&site.0, start());
}

/// The same in a browser: the forms of the pages do it all.
#[test]
fn the_wiki_has_pages_for_all_of_it() {
    let mut site = Site::new();
    let send = |site: &mut Site, form: &str, body: &str| {
        let body = format!("r=kites&page=rules&back=/r/kites/wiki/rules&{body}");
        site.ask("ann", HOST, ["POST", &format!("/post/wiki/{form}"), &body])
            .0
    };
    let (_, missing) = site.page("ann", "rules");
    assert!(missing.contains("href=\"/r/kites/wiki/edit/rules\""));
    let (_, missing) = site.page("bob", "rules");
    assert!(!missing.contains("wiki/edit/rules"));
    assert!(
        site.page("ann", "edit/rules")
            .1
            .contains("action=\"/post/wiki/edit\"")
    );
    assert_eq!(site.page("bob", "edit/rules").0, 403);
    assert_eq!(
        send(&mut site, "edit", "content=%3Cb%3Eone&reason=%3Ci%3E"),
        303
    );
    assert_eq!(send(&mut site, "edit", "content=two"), 303);
    let (_, history) = site.page("ann", "revisions/rules");
    assert!(history.contains("<small>&lt;i&gt;</small>") && history.contains(">Revert</button>"));
    assert!(
        !site
            .page("bob", "revisions/rules")
            .1
            .contains(">Revert</button>")
    );
    assert_eq!(send(&mut site, "alloweditor/add", "username=bob"), 303);
    assert_eq!(send(&mut site, "settings", "permlevel=1"), 303);
    let (_, settings) = site.page("ann", "settings/rules");
    assert!(
        settings.contains("value=\"1\" required checked") && settings.contains("name=\"listed\">")
    );
    assert!(site.page("bob", "rules").1.contains("wiki/edit/rules"));
    assert!(!site.page("bob", "pages").1.contains("wiki/rules\""));
    assert!(site.page("ann", "pages").1.contains("wiki/rules\""));
}
