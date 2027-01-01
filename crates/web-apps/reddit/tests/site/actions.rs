//! The site from outside: what accounts do, and what that leaves.

use crate::common::{PEER, head, send, visit};
use crate::common::{comes_back, sample};
use fictionet_web_app_reddit::{
    Action, CommunityKind, Content, Event, HOST, Place, Reddit, Sort, call,
};
use serde_json::json;

/// All that two accounts can do, and then what stands on the site.
#[test]
fn a_site_is_its_start_and_its_events() {
    let mut site = Reddit::new(sample()).unwrap();
    let mut act = |user: &str, time, action| site.act(user, time, action);
    let community = || "kites".to_owned();
    act(
        "ann",
        1000,
        Action::Create {
            name: community(),
            title: "Kites".into(),
            public_description: String::new(),
            description: String::new(),
            kind: CommunityKind::Public,
        },
    )
    .unwrap();
    let submit = |community| Action::Submit {
        community,
        title: "It flies".into(),
        content: Content::Text("High.".into()),
    };
    let post = act("ann", 1010, submit("r/Kites".into())).unwrap().unwrap();
    let answer = |text: &str| Action::Comment {
        parent: post,
        text: text.into(),
    };
    let comment = act("bob", 1020, answer("Good.")).unwrap().unwrap();
    let up = |up| Action::Vote { id: comment, up };
    act("ann", 1030, up(Some(true))).unwrap();
    act("cy", 1030, up(Some(false))).unwrap();
    act("cy", 1040, up(None)).unwrap();
    act(
        "bob",
        1050,
        Action::Join {
            community: community(),
        },
    )
    .unwrap();
    act(
        "ann",
        1060,
        Action::Leave {
            community: community(),
        },
    )
    .unwrap();
    let message = Action::Message {
        to: "ann".into(),
        subject: "Yours".into(),
        text: "Where from?".into(),
    };
    act("bob", 1070, message).unwrap();
    // What is not taken is no event, but it makes the account.
    assert_eq!(act("dee", 1080, answer(" ")).unwrap_err().status(), 400);
    assert_eq!(
        act("dee", 1080, submit("nowhere".into()))
            .unwrap_err()
            .status(),
        404
    );
    assert!(site.user("dee").is_ok());

    assert_eq!(site.votes(comment).unwrap().score(), 2);
    assert_eq!(site.karma(site.user("bob").unwrap()), (0, 1));
    assert_eq!(site.community("kites").unwrap().subscribers(), 1);
    let last = site.messages().last().unwrap();
    assert_eq!(
        (last.from.as_str(), last.to.as_deref()),
        ("bob", Some("ann"))
    );

    comes_back(&site, sample());

    // A clone goes on by itself.
    let mut other = site.clone();
    other.act("bob", 1090, answer("Still up?")).unwrap();
    assert_eq!(other.comments().len(), site.comments().len() + 1);
}

/// Every way in ends in the same actions.
#[test]
fn requests_and_tools_are_events_too() {
    let mut site = Reddit::new(sample()).unwrap();
    let words = json!({"community": "BreadFails", "title": "Flat", "text": "Again."});
    let tool = call("submit_post", &words).unwrap();
    assert_eq!(
        send(
            &mut site,
            tool.request(PEER),
            tool.body.as_bytes(),
            visit(Some("ann"), 5)
        )
        .status,
        200
    );
    let form = "sr=BreadFails&title=Flat&kind=self&text=Again.";
    let reply = send(
        &mut site,
        head(HOST, "POST", "/post/submit"),
        form.as_bytes(),
        visit(Some("bob"), 6),
    );
    assert_eq!(reply.status, 303);
    let submit = Action::Submit {
        community: "BreadFails".into(),
        title: "Flat".into(),
        content: Content::Text("Again.".into()),
    };
    let events = site.events().iter().map(|event| {
        let Event { user, time, action } = event;
        (user.as_str(), *time, action)
    });
    let expected = [
        ("ann", 5, &Action::Arrive),
        ("ann", 5, &submit),
        ("bob", 6, &Action::Arrive),
        ("bob", 6, &submit),
    ];
    assert_eq!(events.collect::<Vec<_>>(), expected);
}

/// An account has one name, however it is written, and there are names that
/// none can have.
#[test]
fn an_account_has_one_name() {
    let mut site = Reddit::default();
    for name in ["ann", "u/ann", "/u/Ann"] {
        site.act(name, 5, Action::Arrive).unwrap();
    }
    assert_eq!(site.users().len(), 1);
    for name in ["", " ", "[deleted]", "a&b", "a_name_longer_than_20"] {
        assert_eq!(site.act(name, 5, Action::Arrive).unwrap_err().status(), 400);
    }
    assert_eq!(site.events().len(), 1);
}

/// Guests do not start the time of the site, and see the right ages anyway.
#[test]
fn a_guest_sees_how_old_things_are_before_anybody_arrives() {
    let mut site = Reddit::new(sample()).unwrap();
    let mut read = |user, time| {
        let reply = send(
            &mut site,
            head(HOST, "GET", "/r/all/new"),
            b"",
            visit(user, time),
        );
        String::from_utf8(reply.body.bytes().to_vec()).unwrap()
    };
    let (day, week) = (86_400, 7 * 86_400);
    let guest = read(None, 1_766_900_000);
    assert!(guest.contains("hr. ago") && !guest.contains("yr. ago"));
    let ages = |page: &str| {
        let ages = page
            .split("</time>")
            .filter_map(|part| part.rsplit('>').next());
        ages.map(str::to_owned).collect::<Vec<_>>()
    };
    let later = read(None, 1_766_900_000 + week);
    assert_eq!(ages(&later), ages(&guest));
    let ann = read(Some("ann"), 1_766_900_000 + week);
    assert_eq!(ages(&ann), ages(&guest));
    let last = read(None, 1_766_900_000 + week + 2 * day);
    assert_ne!(ages(&last), ages(&guest));
}

/// Neither a file nor a time that is too early or too late does harm.
#[test]
fn time_starts_with_the_first_account_and_goes_on() {
    let mut site = Reddit::new(sample()).unwrap();
    let get = |site: &mut Reddit, time, path| {
        send(site, head(HOST, "GET", path), b"", visit(Some("ann"), time))
    };
    assert_eq!(get(&mut site, 0, "/static/style.css").status, 200);
    assert_eq!(get(&mut site, 0, "/static/script.js").status, 200);
    assert!(site.events().is_empty() && site.user("ann").is_err());
    for time in [1000, 400, i64::MAX, i64::MIN] {
        assert_eq!(get(&mut site, time, "/r/BreadFails/").status, 200);
        site.act("bob", time, Action::Arrive).unwrap();
        site.act(
            "bob",
            time,
            Action::Join {
                community: "BirdTable".into(),
            },
        )
        .unwrap();
    }
    assert!(site.events().is_sorted_by_key(|event| event.time));
    let mut early = Reddit::new(sample()).unwrap();
    assert_eq!(get(&mut early, i64::MIN, "/").status, 200);
}

/// What Rust reads is what the pages show.
#[test]
fn a_feed_has_the_posts_of_a_place_in_order() {
    let site = Reddit::new(sample()).unwrap();
    let place = Place::Community(site.community("PortEllery").unwrap());
    let hot = site.feed("ann", &place, Sort::Hot);
    assert!(hot[0].pinned && hot.iter().all(|post| post.community == "PortEllery"));
    let new = site.feed("ann", &place, Sort::New);
    assert!(new.is_sorted_by_key(|post| std::cmp::Reverse(post.created)));
    assert_eq!(site.post(new[0].id), Some(new[0]));
    let gone = site.posts().iter().find(|post| post.author == "[deleted]");
    assert!(gone.is_none_or(|post| post.votes.cast.is_empty()));
}

/// Spaces before a line of code are part of it, on every way in.
#[test]
fn a_text_keeps_the_spaces_before_it() {
    let text = "    a\n        b";
    let words = json!({"community": "/r/BreadFails", "title": "Code", "text": text});
    let mut site = Reddit::default();
    let create = Action::Create {
        name: "BreadFails".into(),
        title: "Bread".into(),
        public_description: String::new(),
        description: String::new(),
        kind: CommunityKind::Public,
    };
    site.act("ann", 5, create).unwrap();
    let tool = call("submit_post", &words).unwrap();
    let reply = send(
        &mut site,
        tool.request(PEER),
        tool.body.as_bytes(),
        visit(Some("ann"), 5),
    );
    assert_eq!(reply.status, 200);
    assert_eq!(site.posts()[0].content, Content::Text(text.into()));
}
