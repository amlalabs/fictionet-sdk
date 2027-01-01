//! Issues and reviews use the same conversation and number sequence.

use crate::{
    Author, Branches, Change, Comment, Decision, EditIssue, Error, GitHub, Issue, Line, NewIssue,
    Notification, Pull, Reaction, Repository, Review, Role,
    git::{Git, Oid},
};
use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec::Vec,
};

fn text(value: &str, max: usize) -> Result<(), Error> {
    if value.trim().is_empty() || value.chars().count() > max {
        return Err(Error::Invalid("Invalid length"));
    }
    Ok(())
}

impl GitHub {
    pub(crate) fn discuss(
        &self,
        repo: &mut Repository,
        by: &Author,
        role: Role,
        change: &Change,
        id: u64,
    ) -> Result<(), Error> {
        match change {
            Change::Label(label) => {
                text(&label.name, 50)?;
                if label.color.len() != 6
                    || !label.color.bytes().all(|b| b.is_ascii_hexdigit())
                    || repo.labels.contains_key(&label.name)
                {
                    return Err(Error::Invalid("Invalid label"));
                }
                repo.labels.insert(label.name.clone(), label.clone());
            }
            Change::Milestone(m) => {
                text(&m.title, 256)?;
                if repo.milestones.iter().any(|old| old.title == m.title) {
                    return Err(Error::Invalid("Duplicate milestone"));
                }
                repo.milestones.push(m.clone());
            }
            Change::Open(new) => self.open(repo, by, role, id, new)?,
            Change::Edit { number, fields } => {
                let mut issue = repo.issue(*number).ok_or(Error::Missing)?.clone();
                edit(&mut issue, fields, by, role)?;
                if fields.closed == Some(false)
                    && let Some(pull) = &mut issue.pull
                {
                    let source = self.source(repo, pull).ok_or(Error::Missing)?;
                    let head = source.branch(&pull.branches.head)?;
                    pull.base = repo.branch(&pull.branches.base)?;
                    repo.git.import(&source.git, head)?;
                    repo.git.update(
                        &format!("refs/pull/{number}/head"),
                        Some(pull.head),
                        Some(head),
                    )?;
                    pull.head = head;
                }
                self.validate(repo, &mut issue)?;
                repo.issues[number - 1] = issue;
            }
            Change::Comment { number, body, line } => {
                text(body, 65536)?;
                let line = line
                    .as_ref()
                    .map(|line| location(repo, *number, line))
                    .transpose()?;
                let comment = comment(by, id, body, line, None);
                repo.touch(*number, by)?.comments.push(comment);
            }
            Change::EditComment { id, body } => edit_comment(repo, by, role, *id, body.as_ref())?,
            Change::React {
                number,
                comment,
                content,
                add,
            } => {
                let reaction = Reaction {
                    id,
                    author: by.clone(),
                    content: content.clone(),
                };
                react(repo.touch(*number, by)?, *comment, reaction, *add)?;
            }
            _ => self.review_action(repo, by, role, change, id)?,
        }
        Ok(())
    }
    fn review_action(
        &self,
        repo: &mut Repository,
        by: &Author,
        role: Role,
        change: &Change,
        id: u64,
    ) -> Result<(), Error> {
        match change {
            Change::RequestReviews { number, reviewers } => {
                let reviewers = self.participants(repo, reviewers, "Unknown reviewer")?;
                let issue = repo.touch(*number, by)?;
                if issue.author.login != by.login && role < Role::Write {
                    return Err(Error::Forbidden);
                }
                if reviewers.contains(&issue.author.login) {
                    return Err(Error::Invalid("Cannot request review from author"));
                }
                issue
                    .pull
                    .as_mut()
                    .ok_or(Error::Missing)?
                    .requested
                    .extend(reviewers);
            }
            Change::Review {
                number,
                body,
                event,
                comments,
            } => {
                for (index, note) in comments.iter().enumerate() {
                    text(&note.body, 65536)?;
                    let line = location(repo, *number, &note.line)?;
                    let note_id = id + index as u64 + 1;
                    let note = comment(by, note_id, &note.body, Some(line), Some(id));
                    repo.touch(*number, by)?.comments.push(note);
                }
                review(repo.touch(*number, by)?, by, id, body, *event)?;
            }
            Change::Merge { .. } => self.merge(repo, by, change)?,
            _ => return Err(Error::Invalid("Unknown discussion action")),
        }
        Ok(())
    }

    fn merge(&self, repo: &mut Repository, by: &Author, change: &Change) -> Result<(), Error> {
        let Change::Merge {
            number,
            method,
            sha,
            message,
        } = change
        else {
            return Err(Error::Missing);
        };
        let issue = repo
            .issues
            .get(number.wrapping_sub(1))
            .ok_or(Error::Missing)?;
        let pull = issue.pull.as_ref().ok_or(Error::Missing)?;
        if sha.is_some_and(|id| id != pull.head) {
            return Err(Error::Conflict);
        }
        if !self.may_merge(repo, issue) {
            return Err(Error::Blocked);
        }
        let msg = message
            .clone()
            .unwrap_or_else(|| format!("{} (#{number})", issue.title));
        let merged = repo.git.merge(
            pull.base,
            pull.head,
            *method,
            by.signature(&by.email()),
            &msg,
        )?;
        repo.git.update(
            &format!("refs/heads/{}", pull.branches.base),
            Some(pull.base),
            Some(merged),
        )?;
        let issue = repo.touch(*number, by)?;
        issue.closed = Some(by.clone());
        issue.pull.as_mut().ok_or(Error::Missing)?.merged = Some(merged);

        Ok(())
    }

    fn participants(
        &self,
        repo: &Repository,
        names: &BTreeSet<String>,
        invalid: &'static str,
    ) -> Result<BTreeSet<String>, Error> {
        names
            .iter()
            .map(|name| {
                self.person(name)
                    .ok()
                    .filter(|login| self.role(repo, login).is_some())
                    .map(String::from)
                    .ok_or(Error::Invalid(invalid))
            })
            .collect()
    }

    fn validate(&self, repo: &Repository, issue: &mut Issue) -> Result<(), Error> {
        text(&issue.title, 256)?;
        issue.assignees = self.participants(repo, &issue.assignees, "Invalid issue fields")?;
        if issue.body.chars().count() > 65536
            || issue.labels.iter().any(|l| !repo.labels.contains_key(l))
            || issue.assignees.len() > 10
            || issue
                .milestone
                .is_some_and(|m| m == 0 || m > repo.milestones.len())
        {
            return Err(Error::Invalid("Invalid issue fields"));
        }
        Ok(())
    }

    fn open(
        &self,
        repo: &mut Repository,
        by: &Author,
        role: Role,
        id: u64,
        new: &NewIssue,
    ) -> Result<(), Error> {
        if role < Role::Triage
            && (!new.labels.is_empty() || !new.assignees.is_empty() || new.milestone.is_some())
        {
            return Err(Error::Forbidden);
        }
        let number = repo.issues.len() + 1;
        let pull = new
            .pull
            .as_ref()
            .map(|branches| self.propose(repo, by, branches, new.draft, number))
            .transpose()?;
        let mut issue = Issue {
            id,
            number,
            author: by.clone(),
            title: new.title.clone(),
            body: new.body.clone(),
            updated: by.time,
            closed: None,
            labels: new.labels.clone(),
            assignees: new.assignees.clone(),
            milestone: new.milestone,
            pull,
            comments: Vec::new(),
            reactions: Vec::new(),
        };
        self.validate(repo, &mut issue)?;
        repo.issues.push(issue);
        Ok(())
    }

    fn propose(
        &self,
        repo: &mut Repository,
        by: &Author,
        branches: &Branches,
        draft: bool,
        number: usize,
    ) -> Result<Pull, Error> {
        let mut branches = branches.clone();
        let base = repo.branch(&branches.base)?;
        let (head, source_id) = if let Some(fork) = &branches.fork {
            let source = self.visible(fork, &by.login)?;
            if source.parent.as_ref() != Some(&repo.full_name)
                || self.role(source, &by.login) < Some(Role::Write)
            {
                return Err(Error::Forbidden);
            }
            branches.fork = Some(source.full_name.clone());
            let head = source.branch(&branches.head)?;
            repo.git.import(&source.git, head)?;
            (head, source.id)
        } else {
            (repo.branch(&branches.head)?, repo.id)
        };
        if repo.issues.iter().any(|i| {
            i.closed.is_none()
                && i.pull
                    .as_ref()
                    .is_some_and(|p| p.source_id == source_id && p.branches == branches)
        }) {
            return Err(Error::Invalid("A pull request already exists"));
        }
        if repo.git.merge_base(base, head)? == head {
            return Err(Error::Invalid("No commits between branches"));
        }
        repo.git
            .update(&format!("refs/pull/{number}/head"), None, Some(head))?;
        Ok(Pull {
            source_id,
            branches,
            head,
            base,
            draft,
            reviews: Vec::new(),
            requested: BTreeSet::new(),
            merged: None,
        })
    }

    pub(crate) fn refresh(&mut self, name: &str) {
        let Some(source) = self.repository(name) else {
            return;
        };
        let git = source.git.clone();
        let source_id = source.id;
        for repo in self.repos.values_mut() {
            for issue in &mut repo.issues {
                let Some(pull) = issue.pull.as_mut().filter(|_| issue.closed.is_none()) else {
                    continue;
                };
                let branches = &pull.branches;
                if repo.full_name.eq_ignore_ascii_case(name)
                    && let Some(tip) = git.refs().get(&format!("refs/heads/{}", branches.base))
                {
                    pull.base = *tip;
                }
                if pull.source_id == source_id
                    && let Some(tip) = git.refs().get(&format!("refs/heads/{}", branches.head))
                    && *tip != pull.head
                {
                    let reference = format!("refs/pull/{}/head", issue.number);
                    if repo.git.import(&git, *tip).is_ok()
                        && repo
                            .git
                            .update(&reference, Some(pull.head), Some(*tip))
                            .is_ok()
                    {
                        pull.head = *tip;
                    }
                }
            }
        }
    }

    pub(crate) fn source(&self, repo: &Repository, pull: &Pull) -> Option<&Repository> {
        let from = pull.branches.fork.as_ref().unwrap_or(&repo.full_name);
        self.repository(from).filter(|r| r.id == pull.source_id)
    }

    pub(crate) fn may_merge(&self, repo: &Repository, issue: &Issue) -> bool {
        let Some(pull) = &issue.pull else {
            return false;
        };
        if issue.closed.is_some()
            || pull.draft
            || repo.branch(&pull.branches.base) != Ok(pull.base)
            || self
                .source(repo, pull)
                .is_none_or(|r| r.branch(&pull.branches.head) != Ok(pull.head))
        {
            return false;
        }
        matches!(self.review_decision(repo, pull), None | Some("APPROVED"))
    }

    pub(crate) fn review_decision(&self, repo: &Repository, pull: &Pull) -> Option<&'static str> {
        let required = repo.protected.get(&pull.branches.base)?;
        let mut decisions = BTreeMap::new();
        for review in &pull.reviews {
            if review.state != Decision::Comment
                && self.role(repo, &review.author.login) >= Some(Role::Write)
            {
                decisions.insert(&review.author.login, review.state);
            }
        }
        if decisions.values().any(|v| *v == Decision::RequestChanges) {
            Some("CHANGES_REQUESTED")
        } else if decisions.len() < usize::from(*required) {
            Some("REVIEW_REQUIRED")
        } else if decisions.is_empty() {
            None
        } else {
            Some("APPROVED")
        }
    }

    pub(crate) fn notify(&mut self, repo: &Repository, by: &Author, change: &Change) {
        let (number, bodies) = match change {
            Change::Open(new) => (repo.issues.len(), alloc::vec![new.body.as_str()]),
            Change::Comment { number, body, .. } => (*number, alloc::vec![body.as_str()]),
            Change::Review {
                number,
                body,
                comments,
                ..
            } => {
                let mut bodies = alloc::vec![body.as_str()];
                bodies.extend(comments.iter().map(|c| c.body.as_str()));
                (*number, bodies)
            }
            Change::Edit { number, fields } => {
                (*number, fields.body.as_deref().into_iter().collect())
            }
            Change::Merge { number, .. } | Change::RequestReviews { number, .. } => {
                (*number, Vec::new())
            }
            _ => return,
        };
        let Some(issue) = repo.issue(number) else {
            return;
        };
        let mut recipients = BTreeMap::new();
        for u in &repo.watchers {
            recipients.insert(u, "subscribed");
        }
        for c in &issue.comments {
            recipients.insert(&c.author.login, "comment");
        }
        recipients.insert(&issue.author.login, "author");
        for u in &issue.assignees {
            recipients.insert(u, "assign");
        }
        if let Change::RequestReviews { reviewers, .. } = change {
            for account in reviewers.iter().filter_map(|u| self.account(u)) {
                recipients.insert(&account.login, "review_requested");
            }
        }
        for word in bodies.into_iter().flat_map(|body| body.split('@').skip(1)) {
            let login = word
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '-')
                .next()
                .unwrap_or_default();
            if let Some(account) = self.account(login) {
                recipients.insert(&account.login, "mention");
            }
        }
        let recipients: Vec<_> = recipients
            .into_iter()
            .filter(|(u, _)| **u != by.login && self.role(repo, u).is_some())
            .map(|(u, r)| (u.clone(), r))
            .collect();
        for (user, reason) in recipients {
            self.thread(repo, number, by.time, user, reason);
        }
    }
    fn thread(&mut self, repo: &Repository, number: usize, time: i64, user: String, reason: &str) {
        if let Some(n) = self
            .notifications
            .iter_mut()
            .find(|n| n.user == user && n.repository_id == repo.id && n.number == number)
        {
            n.reason = reason.into();
            n.updated = time;
            n.read = None;
        } else {
            self.notifications.push(Notification {
                id: self.notifications.len() as u64 + 1,
                user,
                repo: repo.full_name.clone(),
                repository_id: repo.id,
                number,
                reason: reason.into(),
                updated: time,
                read: None,
            });
        }
    }
}

impl Repository {
    fn touch(&mut self, number: usize, by: &Author) -> Result<&mut Issue, Error> {
        let issue = self
            .issues
            .get_mut(number.wrapping_sub(1))
            .ok_or(Error::Missing)?;
        issue.updated = by.time;
        Ok(issue)
    }
}

impl Pull {
    /// Commits on the source branch absent from the target, oldest first.
    ///
    /// # Errors
    /// The Git database must contain both branches.
    pub fn commits(&self, git: &Git) -> Result<Vec<Oid>, Error> {
        let old: BTreeSet<_> = git.history(self.base)?.into_iter().collect();
        Ok(git
            .history(self.head)?
            .into_iter()
            .rev()
            .filter(|id| !old.contains(id))
            .collect())
    }
}

fn edit(issue: &mut Issue, fields: &EditIssue, by: &Author, role: Role) -> Result<(), Error> {
    if role < Role::Triage
        && (issue.author.login != by.login
            || fields.assignees.is_some()
            || fields.labels.is_some()
            || fields.milestone.is_some())
    {
        return Err(Error::Forbidden);
    }
    if let Some(title) = &fields.title {
        issue.title.clone_from(title);
    }
    if let Some(body) = &fields.body {
        issue.body.clone_from(body);
    }
    if let Some(labels) = &fields.labels {
        issue.labels.clone_from(labels);
    }
    if let Some(assignees) = &fields.assignees {
        issue.assignees.clone_from(assignees);
    }
    if let Some(m) = fields.milestone {
        issue.milestone = (m != 0).then_some(m);
    }
    if let Some(draft) = fields.draft {
        issue.pull.as_mut().ok_or(Error::Missing)?.draft = draft;
    }
    if let Some(closed) = fields.closed {
        if issue.pull.as_ref().is_some_and(|p| p.merged.is_some()) {
            return Err(Error::Conflict);
        }
        issue.closed = closed.then(|| by.clone());
    }
    issue.updated = by.time;
    Ok(())
}

fn comment(
    by: &Author,
    id: u64,
    body: &str,
    line: Option<(Line, Oid)>,
    review: Option<u64>,
) -> Comment {
    Comment {
        id,
        body: body.into(),
        author: by.clone(),
        line,
        review,
        updated: by.time,
        deleted: None,
        reactions: Vec::new(),
    }
}

fn location(repo: &Repository, number: usize, line: &Line) -> Result<(Line, Oid), Error> {
    let pull = repo
        .issue(number)
        .and_then(|i| i.pull.as_ref())
        .ok_or(Error::Missing)?;
    let old = repo.git.files(repo.git.merge_base(pull.base, pull.head)?)?;
    let new = repo.git.files(pull.head)?;
    let bytes = |files: &crate::git::Files| {
        files
            .get(&line.path)
            .and_then(|file| repo.git.object(file.id))
            .map_or(&[][..], |obj| obj.data.as_ref())
    };
    let (a, b) = (bytes(&old), bytes(&new));
    if a.contains(&0)
        || b.contains(&0)
        || !diffy::create_patch_bytes(a, b).hunks().iter().any(|h| {
            let range = if line.left {
                h.old_range()
            } else {
                h.new_range()
            };
            (range.start()..range.end()).contains(&line.line)
        })
    {
        return Err(Error::Invalid("Invalid line"));
    }
    Ok((line.clone(), pull.head))
}

fn edit_comment(
    repo: &mut Repository,
    by: &Author,
    role: Role,
    id: u64,
    body: Option<&String>,
) -> Result<(), Error> {
    let comment = repo
        .issues
        .iter_mut()
        .flat_map(|i| &mut i.comments)
        .find(|c| c.id == id && c.deleted.is_none())
        .ok_or(Error::Missing)?;
    if comment.author.login != by.login && role < Role::Write {
        return Err(Error::Forbidden);
    }
    if let Some(body) = body {
        text(body, 65536)?;
        comment.body.clone_from(body);
    } else {
        comment.deleted = Some(by.clone());
    }
    comment.updated = by.time;
    Ok(())
}

fn review(
    issue: &mut Issue,
    by: &Author,
    id: u64,
    body: &str,
    state: Decision,
) -> Result<(), Error> {
    let pull = issue.pull.as_mut().ok_or(Error::Missing)?;
    if state != Decision::Comment && issue.author.login == by.login {
        return Err(Error::Invalid("Cannot review your own pull request"));
    }
    if body.chars().count() > 65536 {
        return Err(Error::Invalid("Review is too long"));
    }
    if state == Decision::RequestChanges
        || state == Decision::Comment && !issue.comments.iter().any(|c| c.review == Some(id))
    {
        text(body, 65536)?;
    }
    pull.reviews.push(Review {
        id,
        author: by.clone(),
        body: body.into(),
        state,
        commit: pull.head,
    });
    pull.requested.remove(&by.login);
    issue.updated = by.time;
    Ok(())
}

fn react(
    issue: &mut Issue,
    comment: Option<u64>,
    reaction: Reaction,
    add: bool,
) -> Result<(), Error> {
    if !matches!(
        reaction.content.as_str(),
        "+1" | "-1" | "laugh" | "hooray" | "confused" | "heart" | "rocket" | "eyes"
    ) {
        return Err(Error::Invalid("Invalid reaction"));
    }
    let reactions = if let Some(id) = comment {
        &mut issue
            .comments
            .iter_mut()
            .find(|c| c.id == id && c.deleted.is_none())
            .ok_or(Error::Missing)?
            .reactions
    } else {
        &mut issue.reactions
    };
    let at = reactions
        .iter()
        .position(|r| r.author.login == reaction.author.login && r.content == reaction.content);
    match (at, add) {
        (None, true) => reactions.push(reaction),
        (Some(i), false) => {
            reactions.remove(i);
        }
        (None, false) => return Err(Error::Missing),
        (Some(_), true) => return Err(Error::Conflict),
    }
    Ok(())
}

impl Pull {
    /// Whether Git can form a merge commit from these two tips.
    #[must_use]
    pub fn mergeable(&self, git: &Git) -> bool {
        git.can_merge(self.base, self.head)
    }
}
