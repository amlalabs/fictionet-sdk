//! Validate first. Publish one complete event at a time.

use crate::{
    Account, Action, Author, Change, Credential, Error, Event, Gist, GitHub, NewRepository,
    Repository, Role,
    git::{self, Git, Oid, Push, Signature},
};
use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec,
    vec::Vec,
};

impl GitHub {
    /// Applies an action as an existing user, or creates one with
    /// [`Action::SignUp`]. An earlier timestamp uses the previous event's time.
    /// Returns the event id. A review reserves extra ids for its line comments.
    ///
    /// # Errors
    /// A refused action leaves the site unchanged.
    pub fn act(&mut self, user: &str, time: i64, action: Action) -> Result<u64, Error> {
        let time = self
            .events
            .last()
            .map_or(time, |event| event.time.max(time));
        let id = self.last_id + 1;
        let login = if let Action::SignUp { password } = &action {
            if password
                .as_ref()
                .is_some_and(|s| s.len() < 8 || s.len() > 72)
            {
                return Err(Error::Invalid("Invalid password"));
            }
            self.create_account(user, time, password.clone(), BTreeMap::new())?;
            user.to_owned()
        } else {
            let login = self.person(user)?.to_owned();
            let by = Author {
                login: login.clone(),
                time,
            };
            self.apply(&by, &action, id)?;
            login
        };
        self.last_id = match &action {
            Action::Repository {
                change: Change::Review { comments, .. },
                ..
            } => id + comments.len() as u64,
            _ => id,
        };
        self.events.push(Event {
            user: login,
            time,
            action,
        });
        Ok(id)
    }

    fn apply(&mut self, by: &Author, action: &Action, id: u64) -> Result<(), Error> {
        let user = &by.login;
        match action {
            Action::SignUp { .. } => return Err(Error::Conflict),
            Action::Organization { login } => {
                self.create_account(login, by.time, None, [(user.clone(), Role::Admin)].into())?;
            }
            Action::Member {
                organization,
                login,
                role,
            } => {
                let login = self.person(login)?.to_owned();
                let org = self
                    .accounts
                    .get_mut(&organization.to_ascii_lowercase())
                    .ok_or(Error::Missing)?;
                if org.members.get(user) != Some(&Role::Admin) || login == *user {
                    return Err(Error::Forbidden);
                }
                replace(&mut org.members, login, *role);
            }
            Action::Profile { name, bio } => {
                let account = self
                    .accounts
                    .get_mut(&user.to_ascii_lowercase())
                    .ok_or(Error::Missing)?;
                account.name.clone_from(name);
                account.bio.clone_from(bio);
            }
            Action::Token {
                secret,
                scopes,
                expires,
            } => self.issue_token(by, secret, Some(scopes.clone()), *expires)?,
            Action::Session { secret } => {
                self.issue_token(by, secret, None, Some(by.time.saturating_add(31_536_000)))?;
            }
            Action::Revoke { secret } => {
                let token = self
                    .tokens
                    .get_mut(secret)
                    .filter(|t| t.user == *user && !t.revoked)
                    .ok_or(Error::Missing)?;
                token.revoked = true;
            }
            _ => self.activity(by, action, id)?,
        }
        Ok(())
    }
    fn activity(&mut self, by: &Author, action: &Action, id: u64) -> Result<(), Error> {
        let user = &by.login;
        match action {
            Action::Create(new) => self.create_repo(by, new, None, id)?,
            Action::Fork { source, name } => {
                let repo = self.visible(source, user)?;
                let new = NewRepository {
                    name: name.clone(),
                    private: repo.private,
                    description: repo.description.clone(),
                    ..NewRepository::default()
                };
                self.create_repo(by, &new, Some(repo.full_name.clone()), id)?;
            }
            Action::Repository { repo, change } => self.change(by, repo, change, id)?,
            Action::Gist {
                id: existing,
                public,
                description,
                files,
            } => {
                self.gist(by, existing.as_deref(), *public, description, files, id)?;
            }
            Action::DeleteGist { id } => {
                self.gists
                    .get_mut(id)
                    .filter(|g| g.author.login == *user && g.deleted.is_none())
                    .ok_or(Error::Missing)?
                    .deleted = Some(by.time);
            }
            Action::Read { thread } => {
                let mut found = false;
                for n in &mut self.notifications {
                    if n.user == *user && thread.is_none_or(|id| id == n.id) {
                        n.read = Some(by.time);
                        found = true;
                    }
                }
                if thread.is_some() && !found {
                    return Err(Error::Missing);
                }
            }
            _ => return Err(Error::Invalid("Unknown action")),
        }
        Ok(())
    }

    fn issue_token(
        &mut self,
        by: &Author,
        secret: &str,
        scopes: Option<BTreeSet<crate::Scope>>,
        expires: Option<i64>,
    ) -> Result<(), Error> {
        if secret.is_empty()
            || self.tokens.contains_key(secret)
            || expires.is_some_and(|t| t <= by.time)
        {
            return Err(Error::Invalid("Invalid token"));
        }
        self.tokens.insert(
            secret.to_owned(),
            Credential {
                user: by.login.clone(),
                scopes,
                expires,
                revoked: false,
            },
        );
        Ok(())
    }

    fn create_account(
        &mut self,
        login: &str,
        created: i64,
        password: Option<String>,
        members: BTreeMap<String, Role>,
    ) -> Result<(), Error> {
        if login.is_empty()
            || login.len() > 39
            || login.starts_with('-')
            || login.ends_with('-')
            || login.contains("--")
            || !login
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'-')
            || self.account(login).is_some()
        {
            return Err(Error::Invalid("Invalid or unavailable username"));
        }
        let id = self.accounts.len() as u64 + 1;
        self.accounts.insert(
            login.to_ascii_lowercase(),
            Account {
                id,
                login: login.into(),
                password,
                members,
                created,
                name: String::new(),
                bio: String::new(),
            },
        );
        Ok(())
    }

    pub(crate) fn person(&self, user: &str) -> Result<&str, Error> {
        self.account(user)
            .filter(|a| a.members.is_empty())
            .map(|a| a.login.as_str())
            .ok_or(Error::Unauthorized)
    }

    pub(crate) fn visible(&self, name: &str, user: &str) -> Result<&Repository, Error> {
        self.repository(name)
            .filter(|repo| self.role(repo, user).is_some())
            .ok_or(Error::Missing)
    }

    fn gist(
        &mut self,
        by: &Author,
        existing: Option<&str>,
        public: bool,
        description: &str,
        files: &BTreeMap<String, String>,
        id: u64,
    ) -> Result<(), Error> {
        if files.is_empty()
            || files
                .keys()
                .any(|name| name.is_empty() || name.contains(['/', '\0', '\\']))
        {
            return Err(Error::Invalid("Invalid files"));
        }
        let (id, author) = if let Some(key) = existing {
            let old = self
                .gists
                .get(key)
                .filter(|g| g.author.login == by.login && g.deleted.is_none())
                .ok_or(Error::Missing)?;
            if old.public != public {
                return Err(Error::Invalid("Cannot change visibility"));
            }
            (old.id.clone(), old.author.clone())
        } else {
            (format!("{id:032x}"), by.clone())
        };
        self.gists.insert(
            id.clone(),
            Gist {
                id,
                author,
                public,
                description: description.into(),
                files: files.clone(),
                updated: by.time,
                deleted: None,
            },
        );
        Ok(())
    }

    fn create_repo(
        &mut self,
        by: &Author,
        new: &NewRepository,
        parent: Option<String>,
        id: u64,
    ) -> Result<(), Error> {
        let owner = if let Some(org) = &new.organization {
            &self
                .account(org)
                .filter(|a| a.members.get(&by.login) == Some(&Role::Admin))
                .ok_or(Error::Forbidden)?
                .login
        } else {
            &by.login
        };
        let name = &new.name;
        let full_name = format!("{owner}/{name}");
        if matches!(name.as_str(), "" | "." | "..")
            || name.len() > 100
            || name.strip_suffix(".git").is_some()
            || !name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
            || self.repository(&full_name).is_some()
        {
            return Err(Error::Invalid("Invalid or unavailable repository name"));
        }
        let mut git = Git::default();
        let mut default_branch = String::from("main");
        if let Some(source) = &parent {
            let repo = self.visible(source, &by.login)?;
            if repo.names().0 == owner {
                return Err(Error::Invalid("Cannot fork own repository"));
            }
            default_branch.clone_from(&repo.default_branch);
            for (name, tip) in repo.git.refs() {
                if name.starts_with("refs/heads/") || name.starts_with("refs/tags/") {
                    git.import(&repo.git, *tip)?;
                    git.update(name, None, Some(*tip))?;
                }
            }
        } else if new.auto_init {
            let readme = format!("# {name}\n").into_bytes();
            let files = [("README.md".into(), Some(readme))].into();
            let email = by.email();
            let tip = git.edit(None, &files, by.signature(&email), "Initial commit")?;
            git.update("refs/heads/main", None, Some(tip))?;
        }
        let repo = Repository {
            id,
            full_name,
            description: new.description.clone(),
            private: new.private,
            created: by.time,
            updated: by.time,
            parent,
            default_branch,
            git,
            protected: BTreeMap::new(),
            collaborators: BTreeMap::new(),
            stars: BTreeSet::new(),
            watchers: [by.login.clone()].into(),
            issues: Vec::new(),
            labels: BTreeMap::new(),
            milestones: Vec::new(),
            releases: Vec::new(),
            hooks: BTreeMap::new(),
        };
        self.repos.insert(repo.full_name.to_ascii_lowercase(), repo);
        Ok(())
    }

    fn change(&mut self, by: &Author, name: &str, change: &Change, id: u64) -> Result<(), Error> {
        let mut repo = self.visible(name, &by.login)?.clone();
        let role = self.role(&repo, &by.login).ok_or(Error::Missing)?;
        if role < required(change) {
            return Err(Error::Forbidden);
        }
        let key = name.to_ascii_lowercase();
        match change {
            Change::Delete => {
                self.repos.remove(&key);
                for fork in self.repos.values_mut() {
                    if fork.parent.as_ref() == Some(&repo.full_name) {
                        fork.parent = None;
                    }
                }
                return Ok(());
            }
            Change::Star(add) => set(&mut repo.stars, &by.login, *add),
            Change::Watch(add) => set(&mut repo.watchers, &by.login, *add),
            Change::Collaborator { login, role } => {
                let person = self.person(login)?;
                if person == repo.names().0 {
                    return Err(Error::Invalid("Cannot change owner"));
                }
                replace(&mut repo.collaborators, person.into(), *role);
            }
            Change::Protect { branch, approvals } => {
                repo.branch(branch)?;
                if approvals.is_some_and(|n| n > 6) {
                    return Err(Error::Invalid("Invalid approval count"));
                }
                replace(&mut repo.protected, branch.clone(), *approvals);
            }
            Change::Hook { url, events } => repo.hook(url, events)?,
            Change::Objects(objects) => {
                if objects.is_empty() {
                    return Err(Error::Invalid("Missing objects"));
                }
                for object in objects {
                    repo.git.write(object.clone())?;
                }
            }
            Change::Push(push) => repo.push(push)?,
            Change::Ref(update) => repo.push(&Push {
                updates: vec![update.clone()],
                pack: Vec::new(),
            })?,
            Change::Commit {
                branch,
                files,
                message,
            } => {
                repo.record(by, branch, files, message)?;
            }
            Change::Release(release) => repo.release(release)?,
            _ => self.discuss(&mut repo, by, role, change, id)?,
        }
        repo.updated = by.time;
        self.notify(&repo, by, change);
        self.deliver(&repo, by, change);
        self.repos.insert(key, repo);
        if matches!(
            change,
            Change::Push(_) | Change::Commit { .. } | Change::Ref(_) | Change::Merge { .. }
        ) {
            self.refresh(name);
        }
        Ok(())
    }
}

const fn required(change: &Change) -> Role {
    match change {
        Change::Delete
        | Change::Collaborator { .. }
        | Change::Protect { .. }
        | Change::Hook { .. } => Role::Admin,
        Change::Commit { .. }
        | Change::Objects(_)
        | Change::Push(_)
        | Change::Ref(_)
        | Change::Merge { .. }
        | Change::Release(_) => Role::Write,
        Change::Label(_) | Change::Milestone(_) => Role::Triage,
        _ => Role::Read,
    }
}

impl Author {
    pub(crate) fn email(&self) -> String {
        format!("{}@users.noreply.github.com", self.login)
    }
    pub(crate) fn signature<'a>(&'a self, email: &'a str) -> Signature<'a> {
        Signature {
            name: &self.login,
            email,
            time: self.time,
        }
    }
}

impl Repository {
    pub(crate) fn branch(&self, name: &str) -> Result<Oid, Error> {
        self.git
            .refs()
            .get(&format!("refs/heads/{name}"))
            .copied()
            .ok_or(Error::Missing)
    }

    fn push(&mut self, push: &Push) -> Result<(), Error> {
        let unborn = !self
            .git
            .refs()
            .keys()
            .any(|name| name.starts_with("refs/heads/"));
        self.git.receive(push, |update| {
            if let Some(branch) = update.name.strip_prefix("refs/heads/") {
                if self.protected.contains_key(branch)
                    || branch == self.default_branch && update.new == Oid::ZERO
                {
                    return Err(git::Error::Protected);
                }
            } else if !update.name.starts_with("refs/tags/") {
                return Err(git::Error::Invalid);
            }
            Ok(())
        })?;
        if unborn
            && self.branch(&self.default_branch).is_err()
            && let Some(branch) = push
                .updates
                .iter()
                .find_map(|u| u.name.strip_prefix("refs/heads/"))
        {
            self.default_branch = branch.into();
        }
        Ok(())
    }

    fn release(&mut self, release: &crate::Release) -> Result<(), Error> {
        let reference = format!("refs/tags/{}", release.tag_name);
        if self.releases.iter().any(|r| r.tag_name == release.tag_name) {
            return Err(Error::Invalid("Tag already released"));
        }
        if !self.git.refs().contains_key(&reference) {
            let target = if release.target_commitish.is_empty() {
                &self.default_branch
            } else {
                &release.target_commitish
            };
            let id = self.git.resolve(target).ok_or(Error::Missing)?;
            self.git.update(&reference, None, Some(id))?;
        }
        self.releases.push(release.clone());
        Ok(())
    }
}

fn replace<T>(map: &mut BTreeMap<String, T>, name: String, value: Option<T>) {
    if let Some(value) = value {
        map.insert(name, value);
    } else {
        map.remove(&name);
    }
}

fn set(set: &mut BTreeSet<String>, login: &str, add: bool) {
    if add {
        set.insert(login.into());
    } else {
        set.remove(login);
    }
}

impl Repository {
    fn record(
        &mut self,
        by: &Author,
        branch: &str,
        files: &BTreeMap<String, Option<Vec<u8>>>,
        message: &str,
    ) -> Result<(), Error> {
        if self.protected.contains_key(branch) {
            return Err(git::Error::Protected.into());
        }
        let name = format!("refs/heads/{branch}");
        let old = self.git.refs().get(&name).copied();
        if old.is_none() && !self.git.refs().is_empty() {
            return Err(Error::Missing);
        }
        if message.trim().is_empty() || files.is_empty() {
            return Err(Error::Invalid("Missing message or files"));
        }
        let email = by.email();
        let tip = self.git.edit(old, files, by.signature(&email), message)?;
        self.git.update(&name, old, Some(tip))?;
        if old.is_none() {
            self.default_branch = branch.into();
        }
        Ok(())
    }
}

impl Repository {
    fn hook(&mut self, url: &str, events: &BTreeSet<String>) -> Result<(), Error> {
        if !url.starts_with("https://") && !url.starts_with("http://") {
            return Err(Error::Invalid("Invalid URL"));
        }
        if events.iter().any(|event| {
            !matches!(
                event.as_str(),
                "*" | "push"
                    | "pull_request"
                    | "issues"
                    | "issue_comment"
                    | "pull_request_review"
                    | "pull_request_review_comment"
                    | "star"
            )
        }) {
            return Err(Error::Invalid("Unsupported webhook event"));
        }
        replace(
            &mut self.hooks,
            url.into(),
            (!events.is_empty()).then(|| events.clone()),
        );
        Ok(())
    }
}
