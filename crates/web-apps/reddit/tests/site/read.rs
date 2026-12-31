//! Direct reads and the pages built on them.
use crate::common::{NOW, ask, text};
use fictionet_web_app_reddit::{
    Action, CommentSort, HOST, Id, Page, Place, Reddit, Search, Sort, Thing,
};
use serde_json::{Value, json};

fn site() -> Reddit {
    let start = json!({
        "users": [{"name":"sam", "hours_ago":200}, {"name":"ann","hours_ago":200}],
        "communities": [{"creator":"ann","name":"birds","title":"Birds","hours_ago":150}],
        "posts": [
            {"author":"sam","title":"Robin in a hedge","community":"birds","hours_ago":100,"ups":5},
            {"author":"ann","title":"Robin in a tree","community":"birds","hours_ago":12,
             "comments":[{"author":"sam","text":"A new visitor","hours_ago":2},
                         {"author":"sam","text":"Another visitor","hours_ago":1,"ups":10,
                          "replies":[{"author":"ann","text":"Welcome!"}]}]}
        ]
    });
    Reddit::new(serde_json::from_value(start).unwrap()).unwrap()
}

#[test]
fn reading_a_page_never_arrives_or_marks_mail_read() {
    let mut site = site();
    let before = site.clone();
    {
        let view = site.read_as(Some("u/Ann"), NOW).unwrap();
        let one = Page {
            limit: 1,
            ..Page::default()
        };
        let inside = Place::Community(site.community("birds").unwrap());
        let first = view.feed(&inside, Sort::Top, None, one).unwrap();
        assert_eq!(first.things[0].id(), Id::Post(0));
        assert_eq!(view.created(first.things[0]), NOW - 100 * 3600);
        let more = Page {
            after: first.after,
            ..one
        };
        let second = view.feed(&inside, Sort::Top, None, more).unwrap();
        assert_eq!(second.things[0].id(), Id::Post(1));
        let back = Page {
            before: second.before,
            ..one
        };
        assert_eq!(
            view.feed(&inside, Sort::Top, None, back).unwrap().things[0].id(),
            Id::Post(0)
        );
        let all = Page::default();
        let day = Some(NOW - 86400);
        assert_eq!(
            view.feed(&inside, Sort::Top, day, all).unwrap().things[0].id(),
            Id::Post(1)
        );
        let search = Search::Posts {
            community: Some("birds"),
            sort: Sort::Top,
        };
        let found = view.search("rob", search, day, all).unwrap();
        assert_eq!(found.things.len(), 1);
        assert_eq!(found.things[0].id(), Id::Post(1));
        let comments = view
            .search("visitor", Search::Comments { community: None }, None, all)
            .unwrap();
        assert_eq!(comments.things[0].id(), Id::Comment(1));
        let discussion = view
            .thread(Id::Post(1), None, CommentSort::Top, 1, Some(1))
            .unwrap();
        assert_eq!(discussion.threads.shown[0].comment.id, Id::Comment(1));
        assert_eq!(discussion.threads.shown[0].replies.count, 1);
        let inbox = view.inbox(all).unwrap();
        assert!(matches!(inbox.things[0], Thing::Comment(_)));
        assert_eq!(inbox.things.len(), 2);
        assert!(site.read_as(None, NOW).unwrap().inbox(all).is_err());
        assert!(site.read_as(Some("new"), NOW).is_err());
    }
    assert_eq!(site, before);
    let reply = ask(
        &mut site,
        "ann",
        [HOST, "GET", "/r/birds/top.json?t=day", ""],
    );
    let list: Value = serde_json::from_slice(reply.body.bytes()).unwrap();
    assert_eq!(
        list["data"]["children"][0]["data"]["name"],
        Id::Post(1).to_string()
    );
    assert_eq!(site.user("ann").unwrap().unread.len(), 2);
    let page = text(ask(&mut site, "ann", [HOST, "GET", "/message/inbox/", ""]));
    assert!(page.contains("A new visitor"));
    assert!(site.user("ann").unwrap().unread.is_empty());
    assert_eq!(site.events().last().unwrap().action, Action::Read);
}

#[test]
fn feeds_follow_votes_pins_hides_and_new_posts_after_a_fork() {
    let site = site();
    let mut fork = site.clone();
    let first = |site: &Reddit, reader: &str| {
        let inside = Place::Community(site.community("birds").unwrap());
        site.read_as(Some(reader), NOW)
            .unwrap()
            .feed(&inside, Sort::Hot, None, Page::default())
            .unwrap()
            .things[0]
            .id()
    };
    assert_eq!(first(&site, "sam"), Id::Post(1));
    fork.act(
        "ann",
        NOW,
        Action::Pin {
            id: Id::Post(0),
            pinned: true,
        },
    )
    .unwrap();
    assert_eq!(first(&fork, "sam"), Id::Post(0));
    assert_eq!(first(&site, "sam"), Id::Post(1));
    fork.act(
        "sam",
        NOW,
        Action::Hide {
            id: Id::Post(0),
            hidden: true,
        },
    )
    .unwrap();
    assert_eq!(first(&fork, "sam"), Id::Post(1));
    fork.act(
        "ann",
        NOW,
        Action::Submit {
            community: "birds".into(),
            title: "New".into(),
            content: Default::default(),
        },
    )
    .unwrap();
    assert_eq!(first(&fork, "sam"), Id::Post(2));
    fork.act(
        "ann",
        NOW,
        Action::Vote {
            id: Id::Post(2),
            up: None,
        },
    )
    .unwrap();
    assert_eq!(first(&fork, "ann"), Id::Post(0));
}

#[test]
fn a_vote_on_one_comment_keeps_the_other_discussions_shared() {
    let mut site = site();
    for _ in 0..300 {
        site.act(
            "ann",
            NOW,
            Action::Comment {
                parent: Id::Post(0),
                text: "Hello".into(),
            },
        )
        .unwrap();
    }
    let mut fork = site.clone();
    assert_eq!(site.comments().len(), 303);
    let last = Id::Comment(302);
    fork.act(
        "sam",
        NOW,
        Action::Vote {
            id: last,
            up: Some(true),
        },
    )
    .unwrap();
    assert!(std::ptr::eq(
        site.comment(Id::Comment(0)).unwrap(),
        fork.comment(Id::Comment(0)).unwrap()
    ));
    assert_eq!(fork.comments()[302].votes.of("sam"), Some(true));
    assert_eq!(site.comments()[302].votes.of("sam"), None);
    assert_eq!(fork.comments()[302], *fork.comment(last).unwrap());
}
