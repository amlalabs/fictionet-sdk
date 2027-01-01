//! What users write to moderators, and what those answer.

use crate::common::{Fields, NOW, ask, comes_back, text, user};
use fictionet_web_app_reddit::{
    API, Action, Entry, HOST, MailChange, Message, NewCommunity, NewMessage, NewPost, Permit,
    Reddit, Start, Step, Voice,
};
use serde_json::{Value, json};

/// The path of the mail for programs.
const MAIL: &str = "/api/mod/conversations";

/// ann and mo keep r/kites, and pat may do no more there than remove posts. bob
/// wrote to them before the start.
fn start() -> Start {
    Start {
        users: ["ann", "mo", "pat", "bob", "cy"].map(user).into(),
        communities: vec![NewCommunity {
            name: "kites".into(),
            creator: "ann".into(),
            title: "Kites".into(),
            moderators: vec!["mo".into()],
            hours_ago: 9.0,
            ..NewCommunity::default()
        }],
        posts: vec![NewPost {
            community: "kites".into(),
            author: "bob".into(),
            title: "My delta".into(),
            hours_ago: 8.0,
            ..NewPost::default()
        }],
        messages: vec![NewMessage {
            from: "bob".into(),
            to: "r/kites".into(),
            subject: "My post".into(),
            text: "Why is it *gone*?".into(),
            hours_ago: 2.0,
        }],
        ..Start::default()
    }
}

struct Site(Reddit);

impl Site {
    fn new() -> Self {
        let mut site = Self(Reddit::new(start()).unwrap());
        let invite = Action::Invite {
            community: "kites".into(),
            user: "pat".into(),
            permits: Some([Permit::Posts].into()),
        };
        site.0.act("ann", NOW, invite).unwrap();
        let accept = Action::AcceptInvite {
            community: "kites".into(),
        };
        site.0.act("pat", NOW, accept).unwrap();
        site
    }

    /// The status and the JSON that a program gets.
    fn api(&mut self, user: &str, method: &str, path: &str, body: &str) -> (u16, Value) {
        let reply = ask(&mut self.0, user, [API, method, path, body]);
        let status = reply.status;
        (
            status,
            serde_json::from_str(&text(reply)).unwrap_or_default(),
        )
    }

    /// The same for the mail, which must be there.
    fn mail(&mut self, user: &str, path: &str) -> Value {
        let (status, answer) = self.api(user, "GET", &format!("{MAIL}{path}"), "");
        assert_eq!(status, 200, "{path}: {answer}");
        answer
    }

    fn page(&mut self, user: &str, path: &str) -> String {
        let reply = ask(&mut self.0, user, [HOST, "GET", path, ""]);
        assert_eq!(reply.status, 200, "{path}");
        text(reply)
    }

    /// The path of the first conversation in the mail for programs.
    fn first(&self) -> String {
        format!("{MAIL}/{}", self.first_id())
    }

    fn first_id(&self) -> String {
        let id = self.0.conversations()[0].id.to_string();
        id.trim_start_matches("ModmailConversation_").to_owned()
    }

    fn last(&self) -> &Message {
        self.0.messages().last().unwrap()
    }
}

/// A message to a community and all the answers are one conversation, which the
/// user has in its inbox.
#[test]
fn a_user_and_the_moderators_talk() {
    let mut site = Site::new();
    let list = site.mail("mo", "?state=new");
    let id = site.first_id();
    assert_eq!(list["conversationIds"], json!([id]));
    let bob = &list["conversations"][&id];
    assert_eq!(bob["participant"]["name"], "bob");
    assert_eq!(bob["owner"]["displayName"], "kites");
    assert_eq!((&bob["state"], &bob["numMessages"]), (&json!(0), &json!(1)));

    let path = site.first();
    let answer = "body=It+was+a+repost.&isAuthorHidden=true";
    let (status, said) = site.api("mo", "POST", &path, answer);
    assert_eq!((status, &said["conversation"]["state"]), (201, &json!(1)));
    let (status, _) = site.api("ann", "POST", &path, "body=mo+is+strict&isInternal=true");
    assert_eq!(status, 201);

    // bob is told what the community says, and neither who it was nor the note.
    let inbox = site.api("bob", "GET", "/message/inbox", "").1;
    let inbox = inbox["data"]["children"].as_array().unwrap();
    assert_eq!(inbox.len(), 1);
    let got = &inbox[0]["data"];
    assert_eq!(got["author"], Value::Null);
    assert_eq!(got["distinguished"], "moderator");
    assert_eq!(got["subreddit"], "kites");
    assert_eq!(got["subject"], "re: My post");
    let page = site.page("bob", "/message/inbox");
    assert!(page.contains("It was a repost.") && !page.contains("strict"));
    assert!(!page.contains("/user/mo"));
    let sent = site.api("bob", "GET", "/message/sent", "").1;
    assert_eq!(sent["data"]["children"][0]["data"]["dest"], "#kites");
    let sent = site.api("ann", "GET", "/message/sent", "").1.to_string();
    assert!(!sent.contains("strict"));

    // His answer goes to the same conversation, and takes it from the archive.
    assert_eq!(
        site.api("mo", "POST", &format!("{path}/archive"), "").0,
        204
    );
    assert_eq!(
        site.mail("mo", "?state=archived")["conversationIds"],
        json!([id])
    );
    let parent = got["name"].as_str().unwrap();
    let (status, _) = site.api(
        "bob",
        "POST",
        "/api/comment",
        &format!("parent={parent}&text=Oh"),
    );
    assert_eq!(status, 200);
    assert_eq!(site.last().to, None);
    let whole = site.mail("ann", &format!("/{id}"));
    assert_eq!(whole["conversation"]["state"], 1);
    let order = whole["conversation"]["objIds"].as_array().unwrap();
    let keys: Vec<_> = order
        .iter()
        .map(|its| its["key"].as_str().unwrap())
        .collect();
    assert_eq!(
        keys,
        ["messages", "messages", "messages", "modActions", "messages"]
    );
    let said: Vec<_> = order
        .iter()
        .filter_map(|its| {
            let message = &whole["messages"][its["id"].as_str().unwrap()];
            Some((message["author"]["name"].as_str()?, &message["isInternal"]))
        })
        .collect();
    let (yes, no) = (json!(true), json!(false));
    assert_eq!(
        said,
        [("bob", &no), ("mo", &no), ("ann", &yes), ("bob", &no)]
    );
    assert!(
        whole["user"]["recentPosts"]
            .to_string()
            .contains("My delta")
    );
    comes_back(&site.0, start());
}

/// Each moderator has read something or not by itself.
#[test]
fn mail_is_new_to_each_moderator() {
    let mut site = Site::new();
    let new = |site: &mut Site, who: &str| site.mail(who, "/unread/count")["new"].clone();
    let id = site.first_id();
    let page = site.page("mo", "/");
    assert!(page.contains("Mod Mail <span class=\"new\">1</span>"));
    site.mail("mo", &format!("/{id}"));
    assert_eq!(new(&mut site, "mo"), 1);
    site.mail("mo", &format!("/{id}?markRead=True"));
    assert_eq!(new(&mut site, "mo"), 0);
    assert_eq!(new(&mut site, "ann"), 1);
    // The page of a conversation marks it as read.
    site.page("ann", &format!("/mail/all/{id}"));
    assert_eq!(new(&mut site, "ann"), 0);

    let ids = format!("conversationIds={id}");
    assert_eq!(
        site.api("mo", "POST", &format!("{MAIL}/unread"), &ids).0,
        200
    );
    assert_eq!(new(&mut site, "mo"), 1);
    let bulk = format!("{MAIL}/bulk/read?state=new&entity=kites");
    let (_, read) = site.api("mo", "POST", &bulk, "");
    assert_eq!(read, json!({ "conversation_ids": [id] }));
    let (_, read) = site.api("mo", "POST", &bulk, "");
    assert_eq!(read, json!({ "conversation_ids": [] }));
    assert_eq!(site.api("mo", "POST", &format!("{MAIL}/read"), &ids).0, 204);
}

/// Who may not read the mail neither sees it nor changes it.
#[test]
fn only_moderators_of_mail_read_it() {
    let mut site = Site::new();
    let path = site.first();
    for name in ["pat", "bob", "cy"] {
        for path in [MAIL, &path] {
            assert_eq!(site.api(name, "GET", path, "").0, 403, "{name} {path}");
        }
        assert_eq!(site.api(name, "POST", &path, "body=Hi").0, 403);
        assert_eq!(
            site.api(name, "POST", &format!("{path}/archive"), "").0,
            403
        );
        assert_eq!(
            site.api(name, "DELETE", &format!("{path}/highlight"), "").0,
            403
        );
        let start = "srName=kites&to=cy&subject=Hi&body=Hi";
        assert_eq!(site.api(name, "POST", MAIL, start).0, 403);
        assert!(!site.page(name, "/").contains("Mod Mail"));
        let reply = ask(&mut site.0, name, [HOST, "GET", "/mail/all", ""]);
        assert_eq!(reply.status, 403);
    }
    assert_eq!(site.0.conversations().len(), 1);
    assert_eq!(site.0.conversations()[0].entries.len(), 1);
    assert_eq!(site.api("mo", "GET", &format!("{MAIL}/zzz"), "").0, 404);
}

/// A moderator can begin a conversation too, with a user or with the others.
#[test]
fn moderators_begin_conversations() {
    let mut site = Site::new();
    let (status, made) = site.api(
        "mo",
        "POST",
        &format!("{MAIL}/"),
        "srName=kites&to=cy&subject=Welcome&body=Hi&isAuthorHidden=True",
    );
    assert_eq!(status, 201);
    assert_eq!(made["conversation"]["participant"]["name"], "cy");
    assert_eq!(made["conversation"]["isInternal"], false);
    assert_eq!(site.last().to.as_deref(), Some("cy"));
    let compose = "from_sr=kites&to=cy&subject=Rules&text=Read+them";
    let (_, answer) = site.api("mo", "POST", "/api/compose", compose);
    assert_eq!(answer, json!({ "json": { "errors": [] } }));
    assert!(site.page("cy", "/message/inbox").contains("r/kites"));

    let among = "srName=kites&subject=Plans&body=A+contest%3F";
    let (_, made) = site.api("mo", "POST", MAIL, among);
    assert_eq!(made["conversation"]["isInternal"], true);
    let id = made["conversation"]["id"].as_str().unwrap().to_owned();
    site.api("ann", "POST", &format!("{MAIL}/{id}"), "body=Yes");
    assert_eq!(site.last().to, None);
    assert_eq!(site.last().mail.unwrap().voice, Some(Voice::Note));
    assert_eq!(
        site.mail("mo", "?state=mod")["conversationIds"],
        json!([id])
    );
    let all = site.mail("mo", "?state=all");
    assert_eq!(all["conversationIds"].as_array().unwrap().len(), 3);

    // What is wrong with it makes nothing.
    let count = site.0.conversations().len();
    for body in [
        "srName=kites&to=cy&subject=&body=Hi",
        "srName=kites&to=cy&subject=Hi&body=",
        "srName=kites&to=gone&subject=Hi&body=Hi",
    ] {
        let (_, answer) = site.api("mo", "POST", MAIL, body);
        assert!(answer["json"]["errors"][0].is_array(), "{answer}");
    }
    assert_eq!(site.0.conversations().len(), count);
    comes_back(&site.0, start());
}

/// Whoever is muted cannot write to the moderators until the time is over.
#[test]
fn a_muted_user_must_wait() {
    let mut site = Site::new();
    let path = site.first();
    let (_, muted) = site.api("mo", "POST", &format!("{path}/mute?num_hours=168"), "");
    assert_eq!(muted["user"]["muteStatus"]["isMuted"], true);
    assert!(site.last().text.contains("for 7 days"));
    let list = site.api("mo", "GET", "/r/kites/about/muted", "").1;
    assert_eq!(list["data"]["children"][0]["name"], "bob");
    assert!(
        site.page("mo", "/r/kites/about/muted")
            .contains("/user/bob")
    );

    let write = |site: &mut Site, time: i64| {
        let message = Action::Message {
            to: "/r/kites".into(),
            subject: "Hi".into(),
            text: "Hi".into(),
        };
        site.0.act("bob", time, message).map(|_| ())
    };
    let answer = format!("parent={}&text=But", site.last().id);
    let (_, answer) = site.api("bob", "POST", "/api/comment", &answer);
    assert_eq!(answer["json"]["errors"][0][0], "USER_MUTED");
    assert!(write(&mut site, NOW + 167 * 3600).is_err());
    assert!(write(&mut site, NOW + 168 * 3600).is_ok());

    // Without a conversation to say it in, a new one begins.
    let mute = "r=kites&type=muted&name=cy";
    site.api("mo", "POST", "/api/friend", mute);
    let last = site.0.conversations().last().unwrap();
    assert!(last.automatic && last.participant.as_deref() == Some("cy"));
    site.api("mo", "POST", "/api/unfriend", mute);
    assert!(!site.0.community("kites").unwrap().muted.contains_key("cy"));
    let (_, answer) = site.api("mo", "POST", "/api/friend", "r=kites&type=muted&name=ann");
    assert_eq!(answer["json"]["errors"][0][0], "CANT_RESTRICT_MODERATOR");
    comes_back(&site.0, start());
}

/// The buttons of the pages do what the API does.
#[test]
fn the_pages_have_all_of_it() {
    let mut site = Site::new();
    let id = site.first_id();
    let page = format!("/mail/all/{id}");
    let list = site.page("mo", "/mail");
    assert!(list.contains(&page) && list.contains("class=\"unread\""));
    for (action, body, seen) in [
        ("", "body=Sorry", "Sorry"),
        ("", "body=Hm&isInternal=true", "Private Moderator Note"),
        ("", "body=We&isAuthorHidden=true", "as r/kites"),
        ("/highlight", "", "highlighted this conversation"),
        ("/unhighlight", "", "removed the highlight"),
        ("/mute", "num_hours=72", "muted u/bob"),
        ("/unmute", "", "unmuted u/bob"),
        ("/archive", "", "archived this conversation"),
        ("/unarchive", "", "unarchived this conversation"),
    ] {
        let path = format!("/post/mod/conversations/{id}{action}");
        let body = format!("{body}&back={page}");
        let reply = ask(&mut site.0, "mo", [HOST, "POST", &path, &body]);
        assert_eq!(reply.status, 303, "{path}");
        assert!(site.page("mo", &page).contains(seen), "{seen}");
    }
    let form = "srName=kites&to=&subject=Plans&body=Hi";
    let reply = ask(
        &mut site.0,
        "mo",
        [HOST, "POST", "/post/mod/conversations", form],
    );
    let made = reply.header("Location").unwrap().to_owned();
    assert!(site.page("ann", &made).contains("Plans"));
    assert!(
        site.page("bob", "/r/kites/")
            .contains("/message/compose?to=r/kites")
    );
    let steps = site.0.conversations()[0].entries.iter();
    let steps = steps.filter(|entry| {
        matches!(
            entry,
            Entry::Step {
                step: Step::Mute,
                ..
            }
        )
    });
    assert_eq!(steps.count(), 1);
    let first = site.mail("mo", "?state=highlighted");
    assert_eq!(first["conversationIds"], json!([]));
    let mark = MailChange::Highlight {
        id: site.0.conversations()[0].id,
        highlighted: true,
    };
    site.0.act("ann", NOW, Action::Mail(mark)).unwrap();
    assert!(
        site.page("mo", "/mail/highlighted")
            .contains("Highlighted</strong>")
    );
}
