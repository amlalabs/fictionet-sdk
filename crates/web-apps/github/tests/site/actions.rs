use super::{change, fork, replay, site};
use fictionet_web_app_github::{
    Action, Branches, Change, Decision, Error, Line, NewIssue, NewRepository, Role, git::Merge,
};

#[test]
fn a_fork_is_reviewed_updated_and_merged() {
    let mut s = site();
    fork(&mut s);
    let write = |value: &str| Action::Repository {
        repo: "cy/book".into(),
        change: Change::Commit {
            branch: "main".into(),
            files: [("leaf".into(), Some(value.as_bytes().to_vec()))].into(),
            message: "Write a page".into(),
        },
    };
    s.act("cy", 6, write("first")).unwrap();
    let branches = Branches {
        base: "main".into(),
        head: "main".into(),
        fork: Some("cy/book".into()),
    };
    let pull = NewIssue {
        title: "Add page".into(),
        body: "@bob take a look".into(),
        pull: Some(branches),
        ..NewIssue::default()
    };
    s.act("cy", 7, change(Change::Open(pull))).unwrap();
    assert!(
        s.notifications()
            .iter()
            .any(|n| n.user == "bob" && n.reason == "mention")
    );
    s.act(
        "bob",
        8,
        change(Change::Comment {
            number: 1,
            body: "typo".into(),
            line: Some(Line {
                path: "leaf".into(),
                line: 1,
                left: false,
            }),
        }),
    )
    .unwrap();
    let review = |event| {
        change(Change::Review {
            number: 1,
            event,
            body: "See line one".into(),
            comments: Vec::new(),
        })
    };
    let merge = change(Change::Merge {
        number: 1,
        method: Merge::Merge,
        sha: None,
        message: None,
    });
    s.act("ann", 9, review(Decision::Approve)).unwrap();
    s.act("bob", 10, review(Decision::RequestChanges)).unwrap();
    let before = s.clone();
    assert_eq!(s.act("ann", 11, merge.clone()), Err(Error::Blocked));
    assert_eq!(s, before);
    s.act("cy", 12, write("corrected")).unwrap();
    s.act("bob", 13, review(Decision::Approve)).unwrap();
    s.act("ann", 14, merge).unwrap();
    check_merge(&s);
    replay(&s);
}

fn check_merge(s: &fictionet_web_app_github::GitHub) {
    let repo = s.repository("ANN/book").unwrap();
    let pr = repo.issue(1).unwrap().pull.as_ref().unwrap();
    assert_eq!(pr.commits(&repo.git).unwrap().len(), 2);
    assert_eq!(pr.merged, repo.git.resolve("main"));
    let file = repo.git.files(pr.merged.unwrap()).unwrap()["leaf"];
    assert_eq!(&*repo.git.object(file.id).unwrap().data, b"corrected");
}

#[test]
fn old_comment_versions_survive_deletion_and_replay() {
    let mut s = site();
    s.act(
        "cy",
        5,
        change(Change::Open(NewIssue {
            title: "One".into(),
            ..NewIssue::default()
        })),
    )
    .unwrap();
    let id = s
        .act(
            "ann",
            6,
            change(Change::Comment {
                number: 1,
                body: "original".into(),
                line: None,
            }),
        )
        .unwrap();
    s.act(
        "ann",
        7,
        change(Change::EditComment {
            id,
            body: Some("revised".into()),
        }),
    )
    .unwrap();
    s.act("bob", 8, change(Change::EditComment { id, body: None }))
        .unwrap();
    let c = &s.repository("ann/book").unwrap().issue(1).unwrap().comments[0];
    assert_eq!(c.body, "revised");
    assert_eq!(c.deleted.as_ref().unwrap().login, "bob");
    s.act("ann", 9, change(Change::Delete)).unwrap();
    assert!(s.repository("ann/book").is_none());
    assert!(s.events().iter().any(|e|e.time==6&&e.user=="ann"&&matches!(&e.action,Action::Repository{change:Change::Comment{body,..},..} if body=="original")));
    replay(&s);
}

#[test]
fn organization_roles_control_private_access() {
    let mut s = site();
    s.act(
        "ann",
        4,
        Action::Organization {
            login: "club".into(),
        },
    )
    .unwrap();
    s.act(
        "ann",
        5,
        Action::Create(NewRepository {
            name: "secret".into(),
            organization: Some("club".into()),
            private: true,
            ..NewRepository::default()
        }),
    )
    .unwrap();
    let get = |role| Action::Member {
        organization: "club".into(),
        login: "bob".into(),
        role,
    };
    let write = Action::Repository {
        repo: "club/secret".into(),
        change: Change::Commit {
            branch: "main".into(),
            message: "Begin".into(),
            files: [("file".into(), Some(vec![0, 255]))].into(),
        },
    };
    assert_eq!(s.act("bob", 6, write.clone()), Err(Error::Missing));
    s.act("ann", 7, get(Some(Role::Read))).unwrap();
    assert_eq!(s.act("bob", 8, write.clone()), Err(Error::Forbidden));
    s.act("ann", 9, get(Some(Role::Write))).unwrap();
    s.act("bob", 10, write).unwrap();
    s.act("ann", 11, get(None)).unwrap();
    assert_eq!(s.role(s.repository("club/secret").unwrap(), "bob"), None);
    replay(&s);
}
