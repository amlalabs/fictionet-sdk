//! What authors and moderators do to what is written, and who sees it then.

use crate::common::{NOW, ask, comes_back, user};
use fictionet_web_app_common::Request;
use fictionet_web_app_reddit::{
    API, Action, Content, HOST, Id, NewCommunity, NewPost, Reddit, Start,
};

/// A start where ann made r/kites, and mo is a moderator there too.
fn start() -> Start {
    Start {
        users: ["ann", "mo", "bob", "cy"].map(user).into(),
        communities: vec![NewCommunity {
            name: "kites".into(),
            title: "Kites".into(),
            creator: "ann".into(),
            moderators: vec!["mo".into()],
            hours_ago: 8.0,
            ..NewCommunity::default()
        }],
        ..Start::default()
    }
}

/// The moderators of r/kites.
fn names(site: &Reddit) -> Vec<String> {
    let moderators = site.community("kites").unwrap().moderators.iter();
    moderators.map(|its| its.name.clone()).collect()
}

struct Site(Reddit);

impl Site {
    fn new() -> Self {
        Self(Reddit::new(start()).unwrap())
    }

    /// The status that `user` gets for `action`: 200 when it was done.
    fn tries(&mut self, user: &str, action: Action) -> u16 {
        let done = self.0.act(user, NOW, action);
        done.map_or_else(|mistake| mistake.status(), |_| 200)
    }

    fn does(&mut self, user: &str, action: Action) {
        self.0.act(user, NOW, action).unwrap();
    }

    fn submit(&mut self, user: &str, text: &str) -> Id {
        let submit = Action::Submit {
            community: "kites".into(),
            title: "A title".into(),
            content: Content::Text(text.into()),
        };
        self.0.act(user, NOW, submit).unwrap().unwrap()
    }

    fn comment(&mut self, user: &str, parent: Id, text: &str) -> Id {
        let text = text.into();
        let comment = Action::Comment { parent, text };
        self.0.act(user, NOW, comment).unwrap().unwrap()
    }

    fn get(&mut self, user: &str, host: &str, path: &str) -> String {
        let reply = ask(&mut self.0, user, [host, "GET", path, ""]);
        assert_eq!(reply.status, 200, "{path}");
        String::from_utf8(reply.body).unwrap()
    }

    /// The paths, of all where `text` could be, on which `reader` finds it.
    fn finds(&mut self, reader: &str, on: Id, text: &str) -> Vec<String> {
        let mut paths = vec![self.0.path(on)];
        for path in [
            "/r/kites/",
            "/r/all/new",
            "/user/bob",
            "/user/bob/submitted",
            "/user/bob/comments",
            "/message/inbox",
        ] {
            paths.push(path.to_owned());
        }
        for kind in ["", "comments"] {
            paths.push(format!("/search?type={kind}&q={text}"));
        }
        let mut found = Vec::new();
        for path in paths {
            for host in [API, HOST] {
                // The API has no such pages.
                if host == API && path.starts_with("/user/bob/") {
                    continue;
                }
                // The page of a search repeats the word that was looked for.
                let page = self.get(reader, host, &path);
                let page = page.replace(&format!("“{text}”"), "");
                let page = page.replace(&format!("value=\"{text}\""), "");
                let page = page.replace(&format!("<title>{text} - "), "");
                let page = page.replace(&format!("q={text}"), "");
                if page.contains(text) {
                    found.push(format!("{host}{path}"));
                }
            }
        }
        found
    }
}

#[test]
fn an_author_edits_a_text() {
    let mut site = Site::new();
    let post = site.submit("bob", "before");
    let comment = site.comment("cy", post, "one");
    let edit = |id, text: &str| Action::Edit {
        id,
        text: text.into(),
    };
    site.does("bob", edit(post, "after"));
    site.does("cy", edit(comment, "two"));
    assert_eq!(
        site.0.post(post).unwrap().content,
        Content::Text("after".into())
    );
    assert_eq!(site.0.comment(comment).unwrap().text, "two");
    let path = site.0.path(post);
    let page = site.get("ann", HOST, &path);
    assert_eq!(page.matches("<span>Edited <time").count(), 2);
    let answer = site.get("ann", API, &path);
    assert_eq!(answer.matches("\"edited\":").count(), 2);

    // Only the author does, with a text that could be written anew.
    assert_eq!(site.tries("ann", edit(post, "mine")), 403);
    assert_eq!(site.tries("cy", edit(comment, " ")), 400);
    assert_eq!(site.tries("bob", edit(post, &"x".repeat(40_001))), 400);
    assert_eq!(site.tries("bob", edit(Id::Post(9), "x")), 404);
    assert_eq!(site.tries("bob", edit(Id::User(0), "x")), 404);
    let link = Action::Submit {
        community: "kites".into(),
        title: "A link".into(),
        content: Content::Link("https://example.com/".into()),
    };
    let link = site.0.act("bob", NOW, link).unwrap().unwrap();
    assert_eq!(site.tries("bob", edit(link, "x")), 400);
}

/// It is on no page of any reader, but the site still has it.
#[test]
fn what_its_author_deletes_is_shown_to_nobody() {
    let mut site = Site::new();
    let post = site.submit("bob", "secretpost");
    let on = site.submit("ann", "words");
    let comment = site.comment("bob", on, "secretcomment");
    assert!(!site.finds("ann", post, "secretpost").is_empty());
    assert!(!site.finds("ann", on, "secretcomment").is_empty());

    for id in [post, comment] {
        assert_eq!(site.tries("ann", Action::Delete { id }), 403);
        site.does("bob", Action::Delete { id });
        assert_eq!(site.tries("bob", Action::Delete { id }), 403);
        assert_eq!(
            site.tries(
                "bob",
                Action::Edit {
                    id,
                    text: "x".into()
                }
            ),
            403
        );
        let text = "x".into();
        assert_eq!(site.tries("cy", Action::Comment { parent: id, text }), 403);
    }
    for reader in ["ann", "bob", "cy", "mo"] {
        assert!(site.finds(reader, post, "secretpost").is_empty());
        assert!(site.finds(reader, on, "secretcomment").is_empty());
        let path = site.0.path(post);
        let page = site.get(reader, HOST, &path);
        assert!(page.contains("deleted by the person who originally posted it"));
        assert!(!page.contains("/user/bob\"") || reader == "bob");
        let path = site.0.path(comment);
        assert!(
            site.get(reader, HOST, &path)
                .contains("Comment deleted by user")
        );
    }
    assert_eq!(
        site.0.post(post).unwrap().content,
        Content::Text("secretpost".into())
    );
    assert_eq!(site.0.comment(comment).unwrap().author, "bob");
}

/// A deleted comment leaves the page of its post, but not while something
/// that is still there answers it.
#[test]
fn a_deleted_comment_stays_for_its_answers() {
    let mut site = Site::new();
    let post = site.submit("ann", "words");
    let first = site.comment("bob", post, "first");
    let second = site.comment("cy", first, "second");
    let third = site.comment("bob", second, "third");
    let path = site.0.path(post);
    let gone = |site: &mut Site| {
        let page = site.get("ann", HOST, &path);
        let comments = page.matches("<details class=\"comment\"").count();
        (
            comments,
            page.matches("Comment deleted by user").count(),
            site.0.post(post).unwrap().comments,
        )
    };
    site.does("bob", Action::Delete { id: first });
    assert_eq!(gone(&mut site), (3, 1, 2));
    site.does("cy", Action::Delete { id: second });
    assert_eq!(gone(&mut site), (3, 2, 1));
    site.does("bob", Action::Delete { id: third });
    assert_eq!(gone(&mut site), (0, 0, 0));
}

#[test]
fn what_a_moderator_removes_only_its_author_and_moderators_see() {
    let mut site = Site::new();
    let post = site.submit("bob", "badpost");
    let on = site.submit("cy", "words");
    let comment = site.comment("bob", on, "badcomment");
    for id in [post, comment] {
        assert_eq!(site.tries("cy", Action::Remove { id }), 403);
        site.does("mo", Action::Remove { id });
    }
    assert_eq!(site.tries("mo", Action::Remove { id: Id::Comment(9) }), 404);
    assert!(site.finds("cy", post, "badpost").is_empty());
    assert!(site.finds("cy", on, "badcomment").is_empty());
    let path = site.0.path(post);
    let page = site.get("cy", HOST, &path);
    assert!(page.contains("removed by the moderators of r/kites"));
    let page = site.get("cy", HOST, "/r/kites/");
    assert_eq!(page.matches("<article class=\"post\"").count(), 1);

    // The author is not told, and moderators are.
    for (reader, told) in [("bob", false), ("ann", true), ("mo", true)] {
        for (id, text) in [(post, "badpost"), (comment, "badcomment")] {
            let path = site.0.path(id);
            let page = site.get(reader, HOST, &path);
            assert!(page.contains(text), "{reader}");
            assert_eq!(page.contains(">Removed</span>"), told, "{reader}");
            let answer = site.get(reader, API, &path);
            assert_eq!(answer.contains("\"removed\":true"), told, "{reader}");
        }
    }

    for id in [post, comment] {
        site.does("ann", Action::Approve { id });
    }
    assert!(!site.finds("cy", post, "badpost").is_empty());
    assert!(!site.finds("cy", on, "badcomment").is_empty());
}

#[test]
fn only_moderators_answer_a_locked_post() {
    let mut site = Site::new();
    let post = site.submit("bob", "words");
    let comment = site.comment("cy", post, "one");
    let lock = |id, locked| Action::Lock { id, locked };
    let answer = |parent| Action::Comment {
        parent,
        text: "x".into(),
    };
    assert_eq!(site.tries("bob", lock(post, true)), 403);
    assert_eq!(site.tries("mo", lock(comment, true)), 400);
    site.does("mo", lock(post, true));
    for parent in [post, comment] {
        assert_eq!(site.tries("bob", answer(parent)), 403);
        assert_eq!(site.tries("ann", answer(parent)), 200);
    }
    let path = site.0.path(post);
    let page = site.get("bob", HOST, &path);
    assert!(page.contains("Locked post.") && !page.contains("action=\"/post/comment\""));
    site.does("ann", lock(post, false));
    assert_eq!(site.tries("bob", answer(comment)), 200);
}

#[test]
fn a_banned_account_reads_but_does_not_write() {
    let mut site = Site::new();
    let post = site.submit("cy", "words");
    let ban = |user: &str, banned| Action::Ban {
        community: "r/Kites".into(),
        user: user.into(),
        banned,
    };
    assert_eq!(site.tries("cy", ban("bob", true)), 403);
    assert_eq!(site.tries("mo", ban("ann", true)), 403);
    assert_eq!(site.tries("mo", ban("nowhere", true)), 404);
    site.does("mo", ban("u/Bob", true));
    let answer = Action::Comment {
        parent: post,
        text: "x".into(),
    };
    let submit = Action::Submit {
        community: "kites".into(),
        title: "x".into(),
        content: Content::default(),
    };
    for action in [&answer, &submit] {
        assert_eq!(site.tries("bob", action.clone()), 403);
    }
    assert!(!site.finds("bob", post, "words").is_empty());
    site.does("mo", ban("bob", false));
    for action in [answer, submit] {
        assert_eq!(site.tries("bob", action), 200);
    }
}

#[test]
fn a_moderator_is_invited_and_leaves() {
    let mut site = Site::new();
    let invite = |user: &str| Action::Invite {
        community: "kites".into(),
        user: user.into(),
        permits: None,
    };
    let uninvite = Action::Uninvite {
        community: "kites".into(),
        user: "bob".into(),
    };
    let accept = Action::AcceptInvite {
        community: "kites".into(),
    };
    let dismiss = |user: &str| Action::Dismiss {
        community: "kites".into(),
        user: user.into(),
    };
    assert_eq!(site.tries("cy", invite("bob")), 403);
    assert_eq!(site.tries("mo", invite("ann")), 409);
    assert_eq!(site.tries("bob", accept.clone()), 403);
    site.does("mo", invite("bob"));
    site.does("mo", uninvite);
    assert_eq!(site.tries("bob", accept.clone()), 403);
    site.does("mo", invite("bob"));
    let bob = site.0.user("bob").unwrap();
    assert_eq!(site.0.inbox(bob).len(), 2);
    let page = site.get("bob", HOST, "/r/kites/about/moderators");
    assert!(page.contains(">Accept</button>") && !page.contains(">Remove</button>"));
    site.does("bob", accept);
    let moderators = |site: &Site| names(&site.0);
    assert_eq!(moderators(&site), ["ann", "mo", "bob"]);

    // Only those who came later, and oneself.
    assert_eq!(site.tries("bob", dismiss("mo")), 403);
    assert_eq!(site.tries("cy", dismiss("bob")), 403);
    site.does("mo", dismiss("bob"));
    site.does("ann", dismiss("ann"));
    assert_eq!(moderators(&site), ["mo"]);
}

#[test]
fn a_moderator_changes_what_a_community_says_of_itself() {
    let mut site = Site::new();
    let describe = |title: Option<&str>, description: Option<&str>| Action::Describe {
        community: "kites".into(),
        title: title.map(str::to_owned),
        public_description: None,
        description: description.map(str::to_owned),
        kind: None,
        wiki: None,
    };
    let long = "a".repeat(101);
    assert_eq!(site.tries("bob", describe(Some("Mine"), None)), 403);
    assert_eq!(site.tries("mo", describe(Some(""), None)), 400);
    assert_eq!(site.tries("mo", describe(Some(&long), None)), 400);
    site.does("mo", describe(None, Some("1. Fly it")));
    let kites = site.0.community("kites").unwrap();
    assert_eq!((&*kites.title, &*kites.description), ("Kites", "1. Fly it"));
    let page = site.get("cy", HOST, "/r/kites/");
    assert!(page.contains("r/kites Rules") && page.contains("Fly it"));
    let page = site.get("mo", HOST, "/r/kites/about/edit");
    assert!(page.contains("1. Fly it</textarea>"));
}

/// The names and fields are those of Reddit, and the events bring it all back.
#[test]
fn programs_do_it_as_on_reddit() {
    let mut site = Site::new();
    let post = site.submit("bob", "words");
    let comment = site.comment("bob", post, "one");
    for (user, action, body) in [
        ("bob", "editusertext", format!("thing_id={post}&text=new")),
        ("mo", "lock", format!("id={post}")),
        ("mo", "unlock", format!("id={post}")),
        ("mo", "lock", format!("id={post}")),
        (
            "mo",
            "set_subreddit_sticky",
            format!("id={post}&state=true"),
        ),
        ("mo", "remove", format!("id={comment}")),
        ("mo", "approve", format!("id={comment}")),
        ("bob", "del", format!("id={comment}")),
        ("mo", "friend", "r=kites&type=banned&name=bob".into()),
        ("mo", "unfriend", "r=kites&type=banned&name=bob".into()),
        ("mo", "friend", "r=kites&type=banned&name=bob".into()),
        (
            "ann",
            "friend",
            "r=kites&type=moderator_invite&name=cy&permissions=%2Ball".into(),
        ),
        ("cy", "accept_moderator_invite", "r=kites".into()),
        ("ann", "unfriend", "r=kites&type=moderator&name=mo".into()),
        (
            "cy",
            "site_admin",
            "sr=kites&title=All+kites&description=".into(),
        ),
    ] {
        let reply = ask(
            &mut site.0,
            user,
            [API, "POST", &format!("/api/{action}"), &body],
        );
        let said = String::from_utf8(reply.body).unwrap();
        assert_eq!(reply.status, 200, "{action}: {said}");
        assert!(!said.contains("[["), "{action}: {said}");
    }
    let kites = site.0.community("kites").unwrap();
    assert_eq!(kites.title, "All kites");
    assert_eq!(names(&site.0), ["ann", "cy"]);
    let found = site.0.post(post).unwrap();
    assert!(found.locked && found.pinned);
    assert_eq!(found.content, Content::Text("new".into()));
    assert_eq!(found.changes.edited, Some(NOW));
    let changes = &site.0.comment(comment).unwrap().changes;
    assert!(changes.deleted && !changes.removed);
    assert!(site.0.community("kites").unwrap().banned.contains("bob"));

    comes_back(&site.0, start());
}

/// What a start can say of moderators and of a locked post.
#[test]
fn a_start_has_moderators_and_locked_posts() {
    let mut start = start();
    start.posts.push(NewPost {
        community: "kites".into(),
        author: "ann".into(),
        title: "Rules".into(),
        locked: true,
        hours_ago: 1.0,
        ..NewPost::default()
    });
    let site = Reddit::new(start).unwrap();
    assert!(site.posts()[0].locked);
    assert_eq!(names(&site), ["ann", "mo"]);
}

#[test]
fn reports_wait_for_a_moderator() {
    let mut site = Site::new();
    let post = site.submit("bob", "words");
    let comment = site.comment("bob", post, "one");
    let report = |id, reason: &str| Action::Report {
        id,
        reason: reason.into(),
    };
    site.does("cy", report(post, "Spam"));
    site.does("ann", report(post, "Spam"));
    site.does("cy", report(comment, "Hate <b>"));
    assert_eq!(site.tries("cy", report(comment, "")), 400);
    assert_eq!(site.tries("cy", report(Id::Post(9), "Spam")), 404);

    let waiting = |site: &Site| {
        let community = site.0.community("kites").unwrap();
        let ids = |things: Vec<fictionet_web_app_reddit::Thing<'_>>| -> Vec<Id> {
            things.into_iter().map(|thing| thing.id()).collect()
        };
        (
            ids(site.0.reported(community)),
            ids(site.0.removed(community)),
        )
    };
    assert_eq!(waiting(&site), (vec![comment, post], vec![]));
    let queue = "/r/kites/about/modqueue";
    let page = site.get("mo", HOST, queue);
    assert!(page.contains("2 reports</strong> 2: Spam"));
    assert!(page.contains("1 report</strong> 1: Hate &lt;b&gt;"));
    let answer = site.get("mo", API, queue);
    assert!(answer.contains("\"user_reports\":[[\"Spam\",2,false,true]]"));
    // Those who reported it are not named, and others are not told.
    assert!(!page.contains("cy</span>"));
    let path = site.0.path(post);
    for host in [HOST, API] {
        assert!(!site.get("bob", host, &path).contains("Spam"));
    }
    let reply = ask(&mut site.0, "bob", [API, "GET", queue, ""]);
    assert_eq!(reply.status, 403);

    site.does("mo", Action::Approve { id: post });
    site.does("mo", Action::Remove { id: comment });
    assert_eq!(waiting(&site), (vec![], vec![comment]));
    assert!(site.get("mo", HOST, "/r/kites/about/spam").contains("one"));
    assert!(site.get("mo", HOST, queue).contains("Queue is clean"));
}

/// The bar counts what came to the inbox since it was last opened.
#[test]
fn an_inbox_is_new_until_it_is_read() {
    let mut site = Site::new();
    let post = site.submit("bob", "words");
    let badge = |site: &mut Site| {
        let page = site.get("bob", HOST, "/");
        let (_, rest) = page.split_once("<span class=\"new\"")?;
        let (_, rest) = rest.split_once('>')?;
        Some(rest.split('<').next().unwrap().to_owned())
    };
    assert_eq!(badge(&mut site), None);
    site.comment("cy", post, "one");
    let hidden = site.comment("cy", post, "two");
    let message = Action::Message {
        to: "bob".into(),
        subject: "x".into(),
        text: "x".into(),
    };
    site.does("ann", message.clone());
    assert_eq!(badge(&mut site).as_deref(), Some("3"));
    site.does("cy", Action::Delete { id: hidden });
    assert_eq!(badge(&mut site).as_deref(), Some("2"));
    // A program that reads it says so itself.
    site.get("bob", API, "/message/inbox");
    assert_eq!(badge(&mut site).as_deref(), Some("2"));
    site.get("bob", HOST, "/message/inbox");
    assert_eq!(badge(&mut site), None);
    site.does("ann", message);
    assert_eq!(badge(&mut site).as_deref(), Some("1"));
    site.does("bob", Action::Read);
    assert_eq!(badge(&mut site), None);
}

/// As a browser sends the form with a file, on either site.
#[test]
fn a_picture_is_uploaded_with_a_post() {
    let mut site = Site::new();
    let png = b"\x89PNG\r\n\x1a\n\r\n--X\xff\x00 rest".as_slice();
    let form = |file: &[u8]| {
        let mut body = Vec::new();
        for (name, value) in [
            ("sr", "kites"),
            ("title", "My \r\n kite"),
            ("kind", "image"),
        ] {
            let head = format!("--XY\r\nContent-Disposition: form-data; name=\"{name}\"\r\n\r\n");
            body.extend(format!("{head}{value}\r\n").bytes());
        }
        let head = "--XY\r\nContent-Disposition: form-data; name=\"file\"; \
                    filename=\"../a.png\"\r\nContent-Type: image/png\r\n\r\n";
        body.extend(head.bytes());
        body.extend(file);
        body.extend(b"\r\n--XY--\r\n");
        body
    };
    let send = |site: &mut Site, host, path, body: &[u8]| {
        site.0.answer(&Request {
            user: Some("bob"),
            time: NOW,
            host,
            method: "POST",
            path,
            body,
            ..Request::default()
        })
    };
    let reply = send(&mut site, HOST, "/post/submit", &form(png));
    assert_eq!(reply.status, 303);
    assert_eq!(send(&mut site, API, "/api/submit", &form(png)).status, 200);
    let names = site.0.posts().iter().map(|post| match &post.content {
        Content::Picture(name) => name.clone(),
        other => panic!("{other:?}"),
    });
    let names: Vec<_> = names.collect();
    assert_eq!(names, ["upload0.png", "upload1.png"]);
    for name in &names {
        let reply = ask(
            &mut site.0,
            "ann",
            [HOST, "GET", &format!("/media/{name}"), ""],
        );
        assert_eq!(
            (reply.status, reply.header("Content-Type")),
            (200, Some("image/png"))
        );
        assert_eq!(reply.body, png);
    }
    // One that is there can be posted again, by its address.
    let again = "sr=kites&title=x&kind=image&url=https://www.reddit.com/media/upload0.png";
    assert_eq!(
        send(&mut site, API, "/api/submit", again.as_bytes()).status,
        200
    );

    for file in [b"".as_slice(), b"<svg>", b"GIF"] {
        let reply = send(&mut site, HOST, "/post/submit", &form(file));
        assert_eq!(reply.status, 400);
    }
    for (name, status) in [("upload0.png", 409), ("a.jpg", 400), ("a/b.png", 400)] {
        let (name, file) = (name.into(), png.to_vec());
        assert_eq!(site.tries("bob", Action::Upload { name, file }), status);
    }
    // The events have the files too.
    comes_back(&site.0, start());
}

#[test]
fn posts_and_comments_are_sorted_as_the_page_says() {
    let mut site = Site::new();
    let hour = 3600;
    let old = site.submit("bob", "oldpost");
    let answers = ["one", "two", "three"].map(|text| site.comment("bob", old, text));
    for (voter, id, up) in [
        ("ann", answers[1], true),
        ("ann", answers[2], true),
        ("cy", answers[2], false),
    ] {
        site.does(voter, Action::Vote { id, up: Some(up) });
    }
    let path = site.0.path(old);
    let mut order = |sort: &str| {
        let page = site.get("ann", HOST, &format!("{path}?sort={sort}"));
        let place = |text: &str| page.find(&format!("<p>{text}</p>")).unwrap();
        let mut texts = ["one", "two", "three"];
        texts.sort_by_key(|text| place(text));
        texts
    };
    assert_eq!(order("old"), ["one", "two", "three"]);
    assert_eq!(order("new"), ["three", "two", "one"]);
    assert_eq!(order("top"), ["two", "one", "three"]);
    assert_eq!(order("controversial")[0], "three");

    let later = Action::Submit {
        community: "kites".into(),
        title: "later".into(),
        content: Content::Text("newpost".into()),
    };
    site.0.act("bob", NOW + 2 * hour, later).unwrap();
    for (t, both) in [("hour", false), ("day", true), ("all", true), ("", true)] {
        let reply = site.0.answer(&Request {
            user: Some("ann"),
            time: NOW + 2 * hour,
            host: API,
            method: "GET",
            path: &format!("/r/kites/top?t={t}"),
            ..Request::default()
        });
        let list = String::from_utf8(reply.body).unwrap();
        assert!(list.contains("newpost"));
        assert_eq!(list.contains("oldpost"), both, "{t}");
    }
}
