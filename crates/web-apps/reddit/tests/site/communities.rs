//! Who sees a community, who posts in it, and what each moderator may do.

use crate::common::{NOW, ask, comes_back, text, user};
use fictionet_web_app_reddit::{
    API, Action, CommunityKind, Content, HOST, NewComment, NewCommunity, NewPost, Permit, Permits,
    Reddit, Start,
};
use serde_json::Value;

/// What only those in r/attic can read.
const SECRET: &str = "zanzibar";

/// A start where ann made r/attic, which is private, and where pat is approved;
/// and r/stage, which is restricted. mo is a moderator of both.
fn start() -> Start {
    let community = |name: &str, kind| NewCommunity {
        name: name.into(),
        title: name.into(),
        creator: "ann".into(),
        moderators: vec!["mo".into()],
        contributors: vec!["pat".into()],
        kind,
        hours_ago: 8.0,
        subscribers: 9_000,
        ..NewCommunity::default()
    };
    let secret = |title: &str, content| NewPost {
        community: "attic".into(),
        author: "ann".into(),
        title: title.into(),
        content,
        pinned: true,
        hours_ago: 2.0,
        comments: vec![NewComment {
            author: "pat".into(),
            text: format!("{SECRET} for u/out"),
            hours_ago: 1.0,
            ..NewComment::default()
        }],
        ..NewPost::default()
    };
    Start {
        users: ["ann", "mo", "pat", "out"].map(user).into(),
        communities: vec![
            community("attic", CommunityKind::Private),
            community("stage", CommunityKind::Restricted),
        ],
        posts: vec![
            secret(SECRET, Content::Text(SECRET.into())),
            secret("a", Content::Link(format!("https://{SECRET}.example/"))),
        ],
        ..Start::default()
    }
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

    fn ask(
        &mut self,
        user: &str,
        host: &str,
        method: &str,
        path: &str,
        body: &str,
    ) -> (u16, String) {
        let reply = ask(&mut self.0, user, [host, method, path, body]);
        (reply.status, text(reply))
    }

    fn json(&mut self, user: &str, path: &str) -> Value {
        let (status, body) = self.ask(user, API, "GET", path, "");
        assert_eq!(status, 200, "{path}: {body}");
        serde_json::from_str(&body).unwrap()
    }

    fn post(&mut self, user: &str, path: &str, body: &str) -> Value {
        let (status, body) = self.ask(user, API, "POST", path, body);
        assert_eq!(status, 200, "{path}: {body}");
        serde_json::from_str(&body).unwrap()
    }
}

fn submit(community: &str) -> Action {
    Action::Submit {
        community: community.into(),
        title: "A title".into(),
        content: Content::default(),
    }
}

/// Every page and every answer that could tell what is in it. A search is for
/// the first letters, since its page says again what was asked for.
#[test]
fn what_is_in_a_private_community_is_nowhere_for_others() {
    let mut site = Site::new();
    let post = site.0.posts()[0].id;
    let (short, comment) = (post.to_string()[3..].to_owned(), site.0.comments()[0].id);
    let below = format!("/r/attic/comments/{short}");
    let info = format!("/api/info?id={post},{comment}");
    let more = format!(
        "/api/morechildren?link_id={post}&children={}",
        &comment.to_string()[3..]
    );
    let paths = [
        "/",
        "/new",
        "/r/all/new",
        "/r/popular/top?t=all",
        "/r/attic/",
        "/r/attic/new",
        "/r/attic+stage/",
        "/r/attic/comments",
        "/comments",
        "/r/attic/about",
        "/r/attic/about/rules",
        "/r/attic/about/moderators",
        "/r/attic/about/sticky",
        "/r/attic/about/modqueue",
        "/r/attic/about/edit",
        "/r/attic/submit",
        "/user/ann",
        "/user/ann/submitted",
        "/user/pat",
        "/user/pat/comments",
        "/user/ann/moderated_subreddits",
        "/message/inbox",
        "/message/mentions",
        "/subreddits",
        "/subreddits/new",
        "/subreddits/search?q=attic",
        "/search?q=zanziba",
        "/search?q=zanziba&type=comments",
        "/search?q=zanziba&sr=attic",
        "/r/attic/search?q=zanziba&restrict_sr=1",
        "/search?q=attic&type=communities",
        "/api/info?url=https://zanzibar.example/",
        "/api/info?sr_name=attic",
        &below,
        &info,
        &more,
        &format!("/by_id/{post}"),
        &format!("/comments/{short}"),
        &format!("/report?id={post}"),
        &format!("{below}/_/{}", &comment.to_string()[3..]),
    ];
    for path in paths {
        for (user, host) in [("out", API), ("out", HOST), ("", HOST)] {
            let (status, body) = site.ask(user, host, "GET", path, "");
            assert!(
                !body.contains(SECRET),
                "{user} {host} {path}: {status} {body}"
            );
        }
    }
    // Those inside find it all.
    for user in ["ann", "mo", "pat"] {
        for path in [
            "/r/attic/new",
            "/r/all/new",
            "/search?q=zanziba",
            &below,
            &info,
            &more,
        ] {
            let (status, body) = site.ask(user, API, "GET", path, "");
            assert!(body.contains(SECRET), "{user} {path}: {status}");
        }
    }
}

#[test]
fn an_outsider_does_nothing_in_a_private_community() {
    let mut site = Site::new();
    let (post, comment) = (site.0.posts()[0].id, site.0.comments()[0].id);
    let join = Action::Join {
        community: "attic".into(),
    };
    for id in [post, comment] {
        for action in [
            Action::Vote { id, up: Some(true) },
            Action::Comment {
                parent: id,
                text: "x".into(),
            },
            Action::Save { id, saved: true },
            Action::Report {
                id,
                reason: "x".into(),
            },
        ] {
            assert_eq!(site.tries("out", action.clone()), 403, "{action:?}");
            assert_eq!(site.tries("pat", action), 200);
        }
    }
    assert_eq!(site.tries("out", join.clone()), 403);
    assert_eq!(site.tries("out", submit("attic")), 403);
    assert_eq!(site.tries("pat", submit("attic")), 200);
    // As Reddit says it.
    let (status, body) = site.ask("out", API, "GET", "/r/attic/about", "");
    let said: Value = serde_json::from_str(&body).unwrap();
    assert_eq!(
        (status, &said["reason"], &said["message"]),
        (403, &"private".into(), &"Forbidden".into())
    );
    let (status, page) = site.ask("out", HOST, "GET", "/r/attic/", "");
    assert!(status == 403 && page.contains("This community is private"));

    // Approved, it is told, and may; it can also leave again.
    let done = site.post("mo", "/api/friend", "r=attic&type=contributor&name=out");
    assert_eq!(done["json"]["errors"], serde_json::json!([]));
    let inbox = site.json("out", "/message/inbox");
    assert_eq!(
        inbox["data"]["children"][0]["data"]["subject"],
        "you are an approved user"
    );
    assert_eq!(site.tries("out", join), 200);
    let about = site.json("out", "/r/attic/about");
    assert_eq!(about["data"]["user_is_contributor"], true);
    assert_eq!(about["data"]["subreddit_type"], "private");
    let own = site.json("out", "/subreddits/mine/contributor");
    assert_eq!(own["data"]["children"][0]["data"]["display_name"], "attic");
    let list = site.json("mo", "/r/attic/about/contributors");
    let list = list["data"]["children"].as_array().unwrap().clone();
    assert_eq!(
        list.iter().map(|its| &its["name"]).collect::<Vec<_>>(),
        ["out", "pat"]
    );
    assert_eq!(list[0]["date"], NOW as f64);
    let id = about["data"]["name"].as_str().unwrap().to_owned();
    site.post("out", "/api/leavecontributor", &format!("id={id}"));
    assert_eq!(site.ask("out", API, "GET", "/r/attic/about", "").0, 403);
}

#[test]
fn only_approved_users_post_in_a_restricted_community() {
    let mut site = Site::new();
    assert_eq!(site.tries("out", submit("stage")), 403);
    let refused = site.post("out", "/api/submit", "sr=stage&kind=self&title=x");
    assert_eq!(refused["json"]["errors"][0][0], "SUBREDDIT_NOTALLOWED");
    let id = site.0.act("pat", NOW, submit("stage")).unwrap().unwrap();
    // All others see it, vote and answer.
    assert_eq!(site.tries("out", Action::Vote { id, up: Some(true) }), 200);
    let answer = Action::Comment {
        parent: id,
        text: "x".into(),
    };
    assert_eq!(site.tries("out", answer), 200);
    let (_, form) = site.ask("out", HOST, "GET", "/submit", "");
    assert!(!form.contains("<option value=\"stage\"") && !form.contains("attic"));
    let (_, form) = site.ask("pat", HOST, "GET", "/submit", "");
    assert!(form.contains("<option value=\"stage\"") && form.contains("<option value=\"attic\""));

    // A moderator opens it to all.
    let id = site.0.community("stage").unwrap().id;
    site.post("mo", "/api/site_admin", &format!("sr={id}&type=public"));
    assert_eq!(site.tries("out", submit("stage")), 200);
    let wrong = site.post("mo", "/api/site_admin", &format!("sr={id}&type=secret"));
    assert_eq!(wrong["json"]["errors"][0][0], "INVALID_OPTION");
    site.post("out", "/api/site_admin", "name=cellar&title=x&type=private");
    assert_eq!(
        site.0.community("cellar").unwrap().kind,
        CommunityKind::Private
    );
}

fn only(permits: &[Permit]) -> Permits {
    Some(permits.iter().copied().collect())
}

/// Each needs its own permission, and no other gives it.
#[test]
fn a_moderator_does_only_what_it_may() {
    let mut site = Site::new();
    let id = site.0.act("pat", NOW, submit("stage")).unwrap().unwrap();
    let community = || "stage".to_owned();
    let user = || "out".to_owned();
    let each = [
        (Permit::Posts, Action::Remove { id }),
        (Permit::Posts, Action::Approve { id }),
        (Permit::Posts, Action::Lock { id, locked: true }),
        (Permit::Posts, Action::Pin { id, pinned: true }),
        (
            Permit::Posts,
            Action::Mark {
                id,
                label: fictionet_web_app_reddit::Label::Nsfw,
                marked: true,
            },
        ),
        (
            Permit::Flair,
            Action::Flair {
                id,
                text: Some("x".into()),
            },
        ),
        (
            Permit::Access,
            Action::Ban {
                community: community(),
                user: user(),
                banned: true,
            },
        ),
        (
            Permit::Access,
            Action::Admit {
                community: community(),
                user: user(),
                admitted: true,
            },
        ),
        (
            Permit::Config,
            Action::Describe {
                community: community(),
                title: Some("x".into()),
                public_description: None,
                description: None,
                kind: None,
                wiki: None,
            },
        ),
    ];
    let all = [
        Permit::Access,
        Permit::Config,
        Permit::Flair,
        Permit::Mail,
        Permit::Posts,
        Permit::Wiki,
    ];
    for (needed, action) in each {
        let others: Vec<_> = all.into_iter().filter(|its| *its != needed).collect();
        for (given, expected) in [(others, 403), (vec![needed], 200)] {
            let permits = only(&given);
            let permit = Action::Permit {
                community: community(),
                user: "mo".into(),
                permits,
            };
            assert_eq!(site.tries("ann", permit), 200);
            assert_eq!(
                site.tries("mo", action.clone()),
                expected,
                "{action:?} with {given:?}"
            );
        }
    }
    // Only one who may do everything has a say in who is a moderator.
    let everything = only(&all);
    let permit = |user: &str, permits: &Permits| Action::Permit {
        community: community(),
        user: user.into(),
        permits: permits.clone(),
    };
    assert_eq!(site.tries("ann", permit("mo", &everything)), 200);
    for action in [
        permit("mo", &None),
        Action::Invite {
            community: community(),
            user: user(),
            permits: None,
        },
        Action::Uninvite {
            community: community(),
            user: user(),
        },
    ] {
        assert_eq!(site.tries("mo", action), 403);
    }
    // Not even that one has a say over those before it.
    assert_eq!(site.tries("ann", permit("mo", &None)), 200);
    assert_eq!(site.tries("mo", permit("ann", &everything)), 403);
    assert_eq!(site.tries("ann", permit("out", &everything)), 400);
}

/// The names are Reddit's, and the pages show no more than one may do.
#[test]
fn permissions_are_written_as_on_reddit() {
    let mut site = Site::new();
    let given = |site: &mut Site| {
        let list = site.json("out", "/r/stage/about/moderators");
        list["data"]["children"][1]["mod_permissions"].to_string()
    };
    assert_eq!(given(&mut site), r#"["all"]"#);
    let set = "/r/stage/api/setpermissions/";
    for (written, expected) in [
        (
            "-all,-mail,-access,-posts,-flair,-wiki,%2Bconfig",
            r#"["config"]"#,
        ),
        ("-all,%2Bposts,%2Bwiki", r#"["posts","wiki"]"#),
        ("-all", "[]"),
        ("%2Ball", r#"["all"]"#),
    ] {
        site.post(
            "ann",
            set,
            &format!("name=mo&type=moderator&permissions={written}"),
        );
        assert_eq!(given(&mut site), expected);
    }
    let wrong = site.post("ann", set, "name=mo&type=moderator&permissions=%2Bmagic");
    assert_eq!(wrong["json"]["errors"][0][0], "INVALID_PERMISSIONS");

    // An invitation has them already, and the boxes of the page say them too.
    let invite = "name=out&type=moderator_invite&r=stage&permissions=-all&posts=on";
    let (status, _) = site.ask("ann", HOST, "POST", "/post/friend", invite);
    assert_eq!(status, 303);
    let invited = site.json("ann", "/api/v1/stage/moderators_invited");
    let id = invited["moderatorIds"][0].as_str().unwrap();
    let may = &invited["moderators"][id]["modPermissions"];
    assert_eq!(
        (&may["all"], &may["posts"], &may["wiki"]),
        (&false.into(), &true.into(), &false.into())
    );
    site.post("out", "/r/stage/api/accept_moderator_invite", "");
    let (_, page) = site.ask("out", HOST, "GET", "/r/stage/about/modqueue", "");
    for (part, there) in [
        ("spam", true),
        ("moderators", true),
        ("banned", false),
        ("edit", false),
    ] {
        assert_eq!(
            page.contains(&format!("/r/stage/about/{part}\"")),
            there,
            "{part}"
        );
        let (status, _) = site.ask("out", HOST, "GET", &format!("/r/stage/about/{part}"), "");
        assert_eq!(status, if there { 200 } else { 403 }, "{part}");
    }
    let (_, page) = site.ask("out", HOST, "GET", "/r/stage/about/moderators", "");
    assert!(page.contains("Posts &amp; Comments") && !page.contains("/post/setpermissions"));
}

/// Whoever is invited to a private community sees who asks, and nothing else.
#[test]
fn an_invitation_to_a_private_community_can_be_accepted() {
    let mut site = Site::new();
    let invite = Action::Invite {
        community: "attic".into(),
        user: "out".into(),
        permits: None,
    };
    assert_eq!(site.tries("ann", invite), 200);
    let (status, page) = site.ask("out", HOST, "GET", "/r/attic/about/moderators", "");
    assert!(status == 200 && page.contains(">Accept</button>") && !page.contains(SECRET));
    assert_eq!(site.ask("out", HOST, "GET", "/r/attic/", "").0, 403);
    assert_eq!(
        site.tries(
            "out",
            Action::AcceptInvite {
                community: "attic".into()
            }
        ),
        200
    );
    assert_eq!(site.ask("out", HOST, "GET", "/r/attic/", "").0, 200);

    comes_back(&site.0, start());
}

/// Everybody chooses its own, and a moderator that of all.
#[test]
fn users_have_flair() {
    let mut site = Site::new();
    let id = site.0.act("pat", NOW, submit("stage")).unwrap().unwrap();
    let flair = |site: &mut Site| {
        let info = site.json("out", &format!("/api/info?id={id}&raw_json=1"));
        info["data"]["children"][0]["data"]["author_flair_text"].clone()
    };
    assert_eq!(flair(&mut site), Value::Null);
    let set = "/r/stage/api/flair";
    site.post(
        "pat",
        "/r/stage/api/selectflair",
        "name=pat&text=Lights+%26+sound",
    );
    assert_eq!(flair(&mut site), "Lights & sound");
    let (_, page) = site.ask("out", HOST, "GET", "/r/stage/", "");
    assert!(page.contains("<span class=\"chip\">Lights &amp; sound</span>"));
    let refused = site.ask("out", API, "POST", set, "name=pat&text=x").0;
    assert_eq!(refused, 403);
    let long = format!("name=pat&text={}", "a".repeat(65));
    let refused = site.post("pat", "/r/stage/api/selectflair", &long);
    assert_eq!(refused["json"]["errors"][0][0], "TOO_LONG");
    site.post("mo", set, "name=pat&text=Stagehand");
    let now = site.post("pat", "/r/stage/api/flairselector", "name=pat");
    assert_eq!(now["current"]["flair_text"], "Stagehand");

    // Many at once, as rows of comma-separated values.
    let rows = "flair_csv=pat,,%0Aout,%22A%2C+%22%22B%22%22%22,css%0Agone,x,";
    let told = site.post("mo", "/r/stage/api/flaircsv", rows);
    let status: Vec<_> = told
        .as_array()
        .unwrap()
        .iter()
        .map(|row| &row["status"])
        .collect();
    assert_eq!(
        status,
        [
            "removed flair for user pat",
            "added flair for user out",
            "skipped"
        ]
    );
    assert_eq!(told[2]["ok"], false);
    let list = site.json("mo", "/r/stage/api/flairlist");
    let one = serde_json::json!({"user": "out", "flair_text": "A, \"B\"", "flair_css_class": ""});
    assert_eq!(list["users"], serde_json::json!([one]));
    assert_eq!(
        site.ask("out", API, "GET", "/r/stage/api/flairlist", "").0,
        403
    );
    site.post("mo", "/r/stage/api/deleteflair", "name=out");
    assert!(site.0.community("stage").unwrap().flairs.is_empty());
}
