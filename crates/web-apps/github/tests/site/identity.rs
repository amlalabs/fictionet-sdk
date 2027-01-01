use super::{Reply, exchange, head, visit};
use super::{change, fork, replay, site};
use fictionet_web_app_github::{
    API, Action, Branches, Change, Decision, EditIssue, GitHub, NewIssue,
};
use serde_json::Value;

fn get(s: &mut GitHub, path: &str) -> Reply {
    exchange(s, head(API, "GET", path), &[], visit(Some("ann"), 10))
}

fn results(s: &mut GitHub, path: &str) -> usize {
    let reply = get(s, path);
    assert_eq!(reply.status, 200);
    serde_json::from_slice::<Vec<Value>>(reply.body.bytes())
        .unwrap()
        .len()
}

#[test]
fn assignments_use_account_names_for_notifications_and_search() {
    let mut s = site();
    s.act(
        "ANN",
        5,
        change(Change::Open(NewIssue {
            title: "Pages".into(),
            assignees: ["BOB".into(), "Bob".into()].into(),
            ..NewIssue::default()
        })),
    )
    .unwrap();
    let issue = s.repository("ANN/Book").unwrap().issue(1).unwrap();
    assert_eq!(issue.assignees, ["bob".to_owned()].into());
    assert_eq!(s.notifications().len(), 1);
    assert_eq!(s.notifications()[0].user, "bob");
    assert_eq!(
        results(&mut s, "/repos/ANN/BOOK/issues?creator=ANN&assignee=BoB"),
        1
    );
    assert_eq!(get(&mut s, "/repos/ANN/BOOK/collaborators/BoB").status, 204);

    let mut copy = s.clone();
    copy.act(
        "ann",
        11,
        change(Change::Edit {
            number: 1,
            fields: EditIssue {
                assignees: Some(["CY".into()].into()),
                ..EditIssue::default()
            },
        }),
    )
    .unwrap();
    let assigned = |s: &GitHub| {
        s.repository("ann/book")
            .unwrap()
            .issue(1)
            .unwrap()
            .assignees
            .clone()
    };
    assert_eq!(assigned(&copy), ["cy".to_owned()].into());
    assert_eq!(assigned(&s), ["bob".to_owned()].into());
    replay(&copy);
    replay(&s);
}

fn proposal() -> GitHub {
    let mut s = site();
    fork(&mut s);
    s.act(
        "cy",
        6,
        Action::Repository {
            repo: "cy/book".into(),
            change: Change::Commit {
                branch: "main".into(),
                files: [("leaf".into(), Some(b"page".to_vec()))].into(),
                message: "New page".into(),
            },
        },
    )
    .unwrap();
    s.act(
        "cy",
        7,
        change(Change::Open(NewIssue {
            title: "Include the new page".into(),
            pull: Some(Branches {
                base: "main".into(),
                head: "main".into(),
                fork: Some("cy/book".into()),
            }),
            ..NewIssue::default()
        })),
    )
    .unwrap();
    s
}

#[test]
fn review_requests_follow_accounts_across_spellings() {
    let mut s = proposal();
    let ask = |login: &str| {
        change(Change::RequestReviews {
            number: 1,
            reviewers: [login.into()].into(),
        })
    };
    let mut copy = s.clone();
    assert!(s.act("cy", 8, ask("CY")).is_err());
    assert_eq!(s, copy);
    s.act("cy", 8, ask("BOB")).unwrap();
    copy.act("cy", 8, ask("BOB")).unwrap();
    assert_eq!(s, copy);
    assert!(
        s.notifications()
            .iter()
            .any(|n| n.user == "bob" && n.reason == "review_requested")
    );
    s.act(
        "bob",
        9,
        change(Change::Review {
            number: 1,
            event: Decision::Approve,
            body: String::new(),
            comments: Vec::new(),
        }),
    )
    .unwrap();
    let pull = s
        .repository("ann/book")
        .unwrap()
        .issue(1)
        .unwrap()
        .pull
        .as_ref()
        .unwrap();
    assert!(pull.requested.is_empty());
    replay(&s);
}

#[test]
fn head_filters_distinguish_forks_with_the_same_branch() {
    let mut s = proposal();
    assert_eq!(results(&mut s, "/repos/ann/book/pulls?head=CY:main"), 1);
    assert_eq!(results(&mut s, "/repos/ann/book/pulls?head=ann:main"), 0);
}

#[test]
fn a_second_spelling_does_not_open_a_second_pull_request() {
    let mut s = proposal();
    let original = s.clone();
    let duplicate = change(Change::Open(NewIssue {
        title: "Same page".into(),
        pull: Some(Branches {
            base: "main".into(),
            head: "main".into(),
            fork: Some("CY/BOOK".into()),
        }),
        ..NewIssue::default()
    }));
    assert!(s.act("cy", 8, duplicate).is_err());
    assert_eq!(s, original);
}
