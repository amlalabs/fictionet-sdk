//! Ordinary Git speaks smart HTTP to a repository in memory.

use fictionet_web_app_github::git::{Error, Git, Merge, Oid, Push, Signature, Update};
use std::path::Path;
use std::process::{Command, Output};
use std::sync::{Arc, Mutex};

const WHO: Signature<'static> = Signature {
    name: "Alice",
    email: "a@example.org",
    time: 1_735_590_000,
};

fn edit(repo: &mut Git, parent: Option<Oid>, text: &str) -> Oid {
    repo.edit(
        parent,
        &[("src/notes".into(), Some(text.as_bytes().to_vec()))].into(),
        WHO,
        text,
    )
    .unwrap()
}

#[test]
fn merges_separate_edits_and_flags_overlaps() {
    let mut repo = Git::default();
    let base = edit(&mut repo, None, "a\nb\nc\nd\n");
    let left = edit(&mut repo, Some(base), "one\nb\nc\nd\n");
    let right = edit(&mut repo, Some(base), "a\nb\nc\nfour\n");
    let last = edit(&mut repo, Some(right), "a\nb\nc\nlast\n");
    let conflict = edit(&mut repo, Some(base), "two\nb\nc\nd\n");
    for method in [Merge::Merge, Merge::Squash, Merge::Rebase] {
        let id = repo.merge(left, last, method, WHO, "join").unwrap();
        let file = repo.files(id).unwrap()["src/notes"];
        assert_eq!(&*repo.object(file.id).unwrap().data, b"one\nb\nc\nlast\n");
        let commit = repo.commit(id).unwrap();
        match method {
            Merge::Merge => assert_eq!(commit.parents, [left, last]),
            Merge::Squash => assert_eq!(commit.parents, [left]),
            Merge::Rebase => assert_eq!(repo.commit(commit.parents[0]).unwrap().parents, [left]),
        }
        assert_eq!(
            repo.merge(left, conflict, method, WHO, "join"),
            Err(Error::Conflicts(vec!["src/notes".into()]))
        );
    }
}

#[test]
#[ignore = "needs an unprivileged network namespace"]
fn text_conflicts_and_clean_results_agree_with_git_merge_file() {
    loopback::run(compare_merges);
}

fn compare_merges() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let original = "a\nb\nc\nd\n";
    for (ours, theirs) in [
        ("first\nb\nc\nd\n", "a\nb\nc\nlast\n"),
        ("first\nb\nc\nd\n", "a\nsecond\nc\nd\n"),
        ("a\ninsert\nb\nc\nd\n", "a\nb\nc\nlast\n"),
        ("a\nc\nd\n", "a\nother\nc\nd\n"),
        ("a\nb\nc\nd\nleft\n", "a\nb\nc\nd\nright\n"),
    ] {
        for (name, contents) in [("base", original), ("ours", ours), ("theirs", theirs)] {
            std::fs::write(dir.join(name), contents).unwrap();
        }
        let result = run(dir, &["merge-file", "-p", "ours", "base", "theirs"]);
        assert!(matches!(result.status.code(), Some(0 | 1)));
        let mut repo = Git::default();
        let base = edit(&mut repo, None, original);
        let left = edit(&mut repo, Some(base), ours);
        let right = edit(&mut repo, Some(base), theirs);
        let merge = repo.merge(left, right, Merge::Merge, WHO, "Combine");
        if result.status.success() {
            let file = repo.files(merge.unwrap()).unwrap()["src/notes"];
            assert_eq!(&*repo.object(file.id).unwrap().data, result.stdout);
        } else {
            assert_eq!(merge, Err(Error::Conflicts(vec!["src/notes".into()])));
        }
    }
}

#[test]
fn incomplete_or_stale_pushes_install_nothing() {
    let mut repo = Git::default();
    let id = edit(&mut repo, None, "hello");
    let mut push = Push {
        updates: vec![Update {
            name: "refs/heads/work".into(),
            old: Oid::ZERO,
            new: id,
        }],
        pack: repo.pack(&[id], &[]).unwrap(),
    };
    let mut other = Git::default();
    push.pack[9] ^= 1;
    assert_eq!(other.receive(&push, |_| Ok(())), Err(Error::Pack));
    assert_eq!(other, Git::default());
    push.pack[9] ^= 1;
    push.updates.push(Update {
        name: "refs/heads/main".into(),
        old: id,
        new: Oid::ZERO,
    });
    assert_eq!(other.receive(&push, |_| Ok(())), Err(Error::Stale));
    assert_eq!(other, Git::default());
}

#[path = "../../common/tests/support/loopback.rs"]
mod loopback;

fn run(dir: &Path, args: &[&str]) -> Output {
    Command::new("git")
        .current_dir(dir)
        .env_clear()
        .env("PATH", std::env::var_os("PATH").unwrap())
        .env("HOME", dir)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_TERMINAL_PROMPT", "0")
        .args([
            "-c",
            "user.name=Alice",
            "-c",
            "user.email=a@example.org",
            "-c",
            "protocol.version=2",
        ])
        .args(args)
        .output()
        .unwrap()
}

fn git(dir: &Path, args: &[&str]) {
    let output = run(dir, args);
    assert!(
        output.status.success(),
        "{args:?} {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[path = "../examples/serve/http.rs"]
mod http;

use fictionet_web_app_github::{
    Action, Branches, Change, GitHub, NewIssue, NewRepository, Scope, Start,
};

fn action(change: Change) -> Action {
    Action::Repository {
        repo: "alice/book".into(),
        change,
    }
}

fn initial() -> GitHub {
    let mut site = GitHub::default();
    site.act("alice", 1, Action::SignUp { password: None })
        .unwrap();
    site.act(
        "alice",
        2,
        Action::Token {
            secret: "local".into(),
            scopes: [Scope::Repo].into(),
            expires: None,
        },
    )
    .unwrap();
    site.act(
        "alice",
        3,
        Action::Create(NewRepository {
            name: "book".into(),
            ..NewRepository::default()
        }),
    )
    .unwrap();
    site.act(
        "alice",
        4,
        action(Change::Commit {
            branch: "main".into(),
            message: "Start".into(),
            files: [("src/notes".into(), Some(b"start\n".to_vec()))].into(),
        }),
    )
    .unwrap();
    site.act(
        "alice",
        5,
        action(Change::Protect {
            branch: "main".into(),
            approvals: Some(0),
        }),
    )
    .unwrap();
    site
}

fn merge_pull(site: &mut GitHub, base: Oid) {
    let repo = &site.repository("alice/book").unwrap().git;
    assert_eq!(repo.resolve("main"), Some(base));
    let head = repo.resolve("topic").unwrap();
    assert_eq!(repo.resolve("first"), Some(head));
    let new = NewIssue {
        title: "Merge notes".into(),
        pull: Some(Branches {
            base: "main".into(),
            head: "topic".into(),
            fork: None,
        }),
        ..NewIssue::default()
    };
    site.act("alice", 6, action(Change::Open(new))).unwrap();
    site.act(
        "alice",
        7,
        action(Change::Merge {
            number: 1,
            method: Merge::Merge,
            sha: Some(head),
            message: None,
        }),
    )
    .unwrap();
}

#[test]
#[ignore = "needs an unprivileged network namespace"]
fn git_clones_pushes_tags_fetches_and_pulls_a_merge() {
    loopback::run(clone_and_push);
}

fn clone_and_push() {
    let repo = initial();
    let base = repo
        .repository("alice/book")
        .unwrap()
        .git
        .resolve("main")
        .unwrap();
    let repo = Arc::new(Mutex::new(repo));
    let server = Arc::new(http::Gateway::bind().unwrap());
    let url = format!("http://alice:local@{}/alice/book.git", server.address());
    let (s, r) = (server.clone(), repo.clone());
    let worker = std::thread::spawn(move || s.serve(&r, None).unwrap());
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    git(dir, &["clone", &url, "."]);
    git(dir, &["switch", "-c", "topic"]);
    for n in 0..6 {
        std::fs::write(
            dir.join("src/notes"),
            format!("{}{n}\n", "line\n".repeat(4000)),
        )
        .unwrap();
        git(dir, &["commit", "-am", "Write notes"]);
    }
    git(dir, &["tag", "-a", "first", "-m", "First"]);
    git(dir, &["push", "--atomic", "origin", "topic", "first"]);
    let refused = run(dir, &["push", "origin", "topic:main"]);
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("protected branch"));
    merge_pull(&mut repo.lock().unwrap(), base);
    git(dir, &["switch", "main"]);
    git(dir, &["fetch", "origin"]);
    git(dir, &["pull", "--ff-only"]);
    git(dir, &["fsck", "--strict"]);
    assert!(
        std::fs::read_to_string(dir.join("src/notes"))
            .unwrap()
            .ends_with("5\n")
    );
    server.stop();
    worker.join().unwrap();

    let site = repo.lock().unwrap();
    let json = serde_json::to_vec(&Start {
        events: site.events().to_vec(),
    })
    .unwrap();
    let restored = GitHub::new(serde_json::from_slice(&json).unwrap()).unwrap();
    assert_eq!(
        restored.repository("alice/book"),
        site.repository("alice/book")
    );
    assert_eq!(restored.events(), site.events());
}

#[test]
#[ignore = "needs an unprivileged network namespace"]
fn an_unborn_clone_can_publish_the_first_branch_and_fetch_many_refs() {
    loopback::run(publish_first_branch);
}

fn publish_first_branch() {
    let mut site = initial();
    site.act(
        "alice",
        6,
        Action::Create(NewRepository {
            name: "empty".into(),
            ..NewRepository::default()
        }),
    )
    .unwrap();
    let site = Arc::new(Mutex::new(site));
    let server = Arc::new(http::Gateway::bind().unwrap());
    let url = format!("http://alice:local@{}/alice/empty.git", server.address());
    let (s, r) = (server.clone(), site.clone());
    let worker = std::thread::spawn(move || s.serve(&r, None).unwrap());
    let first = tempfile::tempdir().unwrap();
    let dir = first.path();
    git(dir, &["clone", &url, "."]);
    git(dir, &["commit", "--allow-empty", "-m", "Start"]);
    git(dir, &["push", "origin", "main"]);
    let second = tempfile::tempdir().unwrap();
    git(second.path(), &["clone", &url, "."]);
    for n in 0..32 {
        git(dir, &["tag", "-a", &format!("edition-{n}"), "-m", "Notes"]);
    }
    git(dir, &["push", "--tags", "origin"]);
    git(second.path(), &["fetch", "--tags", "origin"]);
    git(
        second.path(),
        &["rev-parse", "--verify", "edition-31^{commit}"],
    );
    git(second.path(), &["fsck", "--strict"]);
    git(dir, &["push", "origin", ":refs/tags/edition-31"]);
    assert!(
        site.lock()
            .unwrap()
            .repository("alice/empty")
            .unwrap()
            .git
            .resolve("edition-31")
            .is_none()
    );
    server.stop();
    worker.join().unwrap();
}
