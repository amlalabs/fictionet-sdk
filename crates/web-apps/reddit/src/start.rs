//! What is on the site from the start.

use alloc::borrow::ToOwned;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use serde::{Deserialize, Serialize};

use crate::accounts::good_password;
use crate::act::{Letter, account, written};
use crate::limit::Limit;
use crate::mail::to_community;
use crate::{
    CommunityKind, Content, DELETED, Event, Id, Label, Mistake, Moderator, Reddit, User,
    WikiChange, WikiMode,
};

/// What is on the site from the start. In JSON it has the same names, but for
/// the pictures, which are files.
///
/// `hours_ago` is an age at `time` or when the first account arrives, fractions allowed.
/// Nothing is older than its author, its community or what it answers. All
/// rules for what accounts write hold here too.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Start {
    /// Fix the date of the initial data in seconds since 1970. Without
    /// this, the first account to arrive fixes it.
    pub time: Option<i64>,
    /// Actions already taken, in order, after the data below. These can
    /// include moderator conversations, votes, edits, saved posts, and
    /// anything else accepted by [`Reddit::act`]. Each uses the same rules
    /// and ids as a live action. [`Reddit::events`] begins after them.
    pub history: Vec<Event>,
    /// The accounts.
    pub users: Vec<NewUser>,
    /// The communities.
    pub communities: Vec<NewCommunity>,
    /// The posts, in any order.
    pub posts: Vec<NewPost>,
    /// The private messages, in any order.
    pub messages: Vec<NewMessage>,
    /// How many requests each user of an app can make in ten minutes. On Reddit
    /// it is 1000. Programs are told how many are left, and clients like PRAW
    /// then wait between their requests, so without a number here there is no
    /// limit.
    pub requests: Option<u32>,
    /// The files of the pictures, by name: JPEG, or as the name ends in `.png`
    /// or `.webp`.
    #[serde(skip)]
    pub pictures: BTreeMap<String, Vec<u8>>,
}

/// An account that is there from the start.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct NewUser {
    /// Its name.
    pub name: String,
    /// Its age.
    pub hours_ago: f64,
    /// Post karma besides what its posts here earned.
    pub link_karma: i32,
    /// Comment karma besides what its comments here earned.
    pub comment_karma: i32,
    /// The password to log in with. Nobody can log in as an account without.
    pub password: Option<String>,
}

/// A community that is there from the start.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct NewCommunity {
    /// Its name, without `r/`.
    pub name: String,
    /// Its title.
    pub title: String,
    /// The account that made it.
    pub creator: String,
    /// One or two sentences for the list of communities.
    pub public_description: String,
    /// The text beside its posts, in Markdown. The page shows a numbered list
    /// in it as the rules. The indented lines under a rule are its longer text.
    pub description: String,
    /// Its age.
    pub hours_ago: f64,
    /// How many subscribers it has. Its creator is one, and so are `members`.
    pub subscribers: u32,
    /// How many visit it in a week who have no accounts here. Its page adds
    /// the accounts that wrote in it in the last seven days. Who only reads is
    /// not counted.
    pub weekly_visitors: u32,
    /// The accounts that joined it, besides its creator.
    pub members: Vec<String>,
    /// The accounts that keep order in it, besides its creator. They may do
    /// everything.
    pub moderators: Vec<String>,
    /// Who can see it and post in it.
    pub kind: CommunityKind,
    /// Its approved users.
    pub contributors: Vec<String>,
    /// Who can write in its wiki.
    pub wiki_mode: WikiMode,
    /// The pages of its wiki.
    pub wiki: Vec<NewWikiPage>,
    /// The name of the picture that stands for it. A plain one without.
    pub icon: Option<String>,
    /// The name of the picture at the top of its page. A plain one without.
    pub banner: Option<String>,
}

impl Default for NewCommunity {
    fn default() -> Self {
        Self {
            name: String::new(),
            title: String::new(),
            creator: String::new(),
            public_description: String::new(),
            description: String::new(),
            hours_ago: 0.0,
            subscribers: 1,
            weekly_visitors: 0,
            members: Vec::new(),
            moderators: Vec::new(),
            kind: CommunityKind::Public,
            contributors: Vec::new(),
            wiki_mode: WikiMode::default(),
            wiki: Vec::new(),
            icon: None,
            banner: None,
        }
    }
}

/// A page of a wiki that is there from the start.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct NewWikiPage {
    /// Its name, like `index`, which a wiki opens with, or `guides/pruning`.
    pub name: String,
    /// Who wrote it: the creator of the community, or a moderator.
    pub author: String,
    /// Its text, in Markdown.
    pub text: String,
    /// Its age.
    pub hours_ago: f64,
}

/// A post that is there from the start.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct NewPost {
    /// The name of its community.
    pub community: String,
    /// Who wrote it. `[deleted]` is somebody whose account is gone.
    pub author: String,
    /// Its title.
    pub title: String,
    /// What is under the title.
    pub content: Content,
    /// A short label, of at most 64 characters.
    pub flair: Option<String>,
    /// Whether it is first in its community under Hot.
    pub pinned: bool,
    /// Whether only moderators can answer it.
    pub locked: bool,
    /// What it is marked as.
    pub labels: Vec<Label>,
    /// Its age.
    pub hours_ago: f64,
    /// How many upvotes it has. Its author's is one, so it is not 0.
    pub ups: u32,
    /// How many downvotes it has.
    pub downs: u32,
    /// Named votes included in `ups` and `downs`, besides the author's
    /// own upvote. True for up, false for down.
    pub votes: BTreeMap<String, bool>,
    /// The comments that answer it.
    pub comments: Vec<NewComment>,
}

impl Default for NewPost {
    fn default() -> Self {
        Self {
            community: String::new(),
            author: String::new(),
            title: String::new(),
            content: Content::default(),
            flair: None,
            pinned: false,
            locked: false,
            labels: Vec::new(),
            hours_ago: 0.0,
            ups: 1,
            downs: 0,
            votes: BTreeMap::new(),
            comments: Vec::new(),
        }
    }
}

/// A comment that is there from the start.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct NewComment {
    /// Who wrote it, as for a post.
    pub author: String,
    /// Its text, in Markdown.
    pub text: String,
    /// Its age.
    pub hours_ago: f64,
    /// How many upvotes it has. Its author's is one, so it is not 0.
    pub ups: u32,
    /// How many downvotes it has.
    pub downs: u32,
    /// Named votes included in `ups` and `downs`, besides the author's
    /// own upvote. True for up, false for down.
    pub votes: BTreeMap<String, bool>,
    /// The comments that answer it.
    pub replies: Vec<Self>,
}

impl Default for NewComment {
    fn default() -> Self {
        Self {
            author: String::new(),
            text: String::new(),
            hours_ago: 0.0,
            ups: 1,
            downs: 0,
            votes: BTreeMap::new(),
            replies: Vec::new(),
        }
    }
}

/// A private message that is there from the start.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct NewMessage {
    /// Who sent it.
    pub from: String,
    /// Who it is for: an account, or as `r/name` the moderators of a community.
    pub to: String,
    /// Its subject.
    pub subject: String,
    /// Its text, in Markdown.
    pub text: String,
    /// Its age.
    pub hours_ago: f64,
}

impl Reddit {
    /// The site with what `start` says.
    ///
    /// # Errors
    ///
    /// When `start` breaks a rule of the site.
    pub fn new(start: Start) -> Result<Self, Mistake> {
        let pictures = start.pictures.into_iter();
        let mut site = Self {
            pictures: pictures
                .map(|(name, file)| (name, file.into()))
                .collect::<BTreeMap<_, _>>()
                .into(),
            limit: start.requests.map(Limit::new),
            ..Self::default()
        };
        for user in &start.users {
            let at = |mistake: Mistake| mistake.at(&format!("user {}", user.name));
            site.load_user(user).map_err(at)?;
        }
        for community in &start.communities {
            let at = |mistake: Mistake| mistake.at(&format!("community {}", community.name));
            site.load_community(community).map_err(at)?;
        }
        // Ids are given in the order of time.
        let mut posts: Vec<_> = start.posts.iter().collect();
        posts.sort_by(|a, b| b.hours_ago.total_cmp(&a.hours_ago));
        for post in posts {
            let at = |mistake: Mistake| mistake.at(&format!("post {:?}", post.title));
            site.load_post(post).map_err(at)?;
        }
        let mut messages: Vec<_> = start.messages.iter().collect();
        messages.sort_by(|a, b| b.hours_ago.total_cmp(&a.hours_ago));
        for message in messages {
            let at = |mistake: Mistake| mistake.at(&format!("message {:?}", message.subject));
            site.load_message(message).map_err(at)?;
        }
        site.index.loaded();
        if let Some(time) = start.time {
            site.begin(time);
        } else {
            site.ranks = crate::ranking::Ranking::build(&site.posts).into();
        }
        for event in start.history {
            site.act(&event.user, event.time, event.action)?;
        }
        site.prehistory = site.events.len();
        Ok(site)
    }

    fn load_user(&mut self, start: &NewUser) -> Result<(), Mistake> {
        let name = account(&start.name)?;
        if self.user(name).is_ok() {
            return Err(Mistake::bad("it is there twice"));
        }
        if let Some(password) = &start.password {
            good_password(password)?;
        }
        let created = ago(start.hours_ago, i64::MIN)?;
        let id = Id::User(self.users.len());
        self.add_user(User {
            link_karma: start.link_karma.into(),
            comment_karma: start.comment_karma.into(),
            password: start.password.clone(),
            ..User::new(id, name, created)
        });
        Ok(())
    }

    fn load_community(&mut self, start: &NewCommunity) -> Result<(), Mistake> {
        let creator = self.user(&start.creator)?;
        let created = ago(start.hours_ago, creator.created)?;
        let creator = creator.name.clone();
        let texts = [
            &*start.title,
            &*start.public_description,
            &*start.description,
        ];
        self.add_community(&creator, created, &start.name, texts, start.kind)?;
        for name in start.icon.iter().chain(&start.banner) {
            self.picture(name)?;
        }
        let accounts = |names: &[String]| {
            let names = names.iter().map(|name| Ok(self.user(name)?.name.clone()));
            names.collect::<Result<Vec<_>, Mistake>>()
        };
        let (members, moderators) = (accounts(&start.members)?, accounts(&start.moderators)?);
        let contributors = accounts(&start.contributors)?;
        if let Some(community) = self.communities.last_mut() {
            community.members.extend(members);
            for name in moderators {
                if !community.is_moderator(&name) {
                    let permits = None;
                    community.moderators.push(Moderator { name, permits });
                }
            }
            community.contributors.extend(contributors);
            community.weekly_visitors = start.weekly_visitors;
            community.icon.clone_from(&start.icon);
            community.banner.clone_from(&start.banner);
            let earlier = (start.subscribers as usize).checked_sub(community.members.len());
            let earlier = earlier.and_then(|earlier| u32::try_from(earlier).ok());
            community.earlier = earlier.ok_or_else(|| {
                Mistake::bad("subscribers must be at least its creator and its members")
            })?;
        }
        for page in &start.wiki {
            let author = self.user(&page.author)?;
            let written = ago(page.hours_ago, created.max(author.created))?;
            let author = author.name.clone();
            let change = WikiChange::Edit {
                page: page.name.clone(),
                text: page.text.clone(),
                reason: None,
                previous: None,
            };
            self.change_wiki(&author, written, &start.name, &change)?;
        }
        if let Some(community) = self.communities.last_mut() {
            community.wiki.mode = start.wiki_mode;
        }
        Ok(())
    }

    fn load_post(&mut self, start: &NewPost) -> Result<(), Mistake> {
        let (author, since) = self.writer(&start.author)?;
        let since = self.community(&start.community)?.created.max(since);
        let created = ago(start.hours_ago, since)?;
        if let Some(flair) = &start.flair {
            written("flair", flair, 64)?;
        }
        let content = start.content.clone();
        let id = self.add_post(&author, created, &start.community, &start.title, content)?;
        if let Some(post) = self.posts.last_mut() {
            post.flair.clone_from(&start.flair);
            post.pinned = start.pinned;
            post.locked = start.locked;
            post.changes.labels.extend(&start.labels);
        }
        self.load_votes(id, &author, start.ups, start.downs, &start.votes)?;
        self.load_comments(id, created, &start.comments)
    }

    fn load_message(&mut self, start: &NewMessage) -> Result<(), Mistake> {
        let from = self.user(&start.from)?;
        let (from, since) = (from.name.clone(), from.created);
        if let Some(name) = to_community(&start.to) {
            let created = ago(start.hours_ago, since.max(self.community(name)?.created))?;
            self.write_to_moderators(&from, created, name, (&start.subject, &start.text))?;
        } else {
            let created = ago(start.hours_ago, since.max(self.user(&start.to)?.created))?;
            let letter = Letter::new(&start.to, &start.subject, &start.text);
            self.add_message(&from, created, letter)?;
        }
        Ok(())
    }

    /// The name of the account `name`, and since when it is there. [`DELETED`]
    /// was always there.
    fn writer(&self, name: &str) -> Result<(String, i64), Mistake> {
        if name == DELETED {
            return Ok((name.to_owned(), i64::MIN));
        }
        let user = self.user(name)?;
        Ok((user.name.clone(), user.created))
    }

    fn load_comments(
        &mut self,
        parent: Id,
        since: i64,
        comments: &[NewComment],
    ) -> Result<(), Mistake> {
        for start in comments {
            let (author, there) = self.writer(&start.author)?;
            let created = ago(start.hours_ago, since.max(there))?;
            let id = self.add_comment(&author, created, parent, &start.text)?;
            self.load_votes(id, &author, start.ups, start.downs, &start.votes)?;
            self.load_comments(id, created, &start.replies)?;
        }
        Ok(())
    }

    fn load_votes(
        &mut self,
        id: Id,
        author: &str,
        ups: u32,
        downs: u32,
        named: &BTreeMap<String, bool>,
    ) -> Result<(), Mistake> {
        let mut cast = BTreeMap::new();
        for (name, &up) in named {
            let voter = self.user(name)?;
            if voter.name == author || cast.insert(voter.name.clone(), up).is_some() {
                return Err(Mistake::bad("one vote per account, including the author's"));
            }
        }
        if let Some(votes) = self.votes_mut(id) {
            let others = ups.checked_sub(1);
            votes.earlier_ups =
                others.ok_or_else(|| Mistake::bad("ups must be at least 1, that of its author"))?;
            // An account that is gone has no vote here.
            if author == DELETED {
                votes.cast.clear();
                votes.earlier_ups = ups;
            }
            votes.earlier_downs = downs;
            for (name, up) in cast {
                let total = if up {
                    &mut votes.earlier_ups
                } else {
                    &mut votes.earlier_downs
                };
                *total = total
                    .checked_sub(1)
                    .ok_or_else(|| Mistake::bad("named votes exceed the totals"))?;
                votes.cast.insert(name, up);
            }
        }
        Ok(())
    }
}

/// The time `hours` before 0, which must not be before `since`.
fn ago(hours: f64, since: i64) -> Result<i64, Mistake> {
    if !(0.0..=1e6).contains(&hours) {
        return Err(Mistake::bad("hours_ago is a number from 0 to 1000000"));
    }
    let time = -libm::round(hours * 3600.0) as i64;
    if time < since {
        return Err(Mistake::bad(format!(
            "{hours} hours ago its author, its community or what it answers was not there yet"
        )));
    }
    Ok(time)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Action;

    fn start() -> serde_json::Value {
        serde_json::json!({
            "users": [{"name": "ann", "hours_ago": 100, "link_karma": 5},
                {"name": "cy", "hours_ago": 60}],
            "messages": [{
                "from": "ann", "to": "cy", "subject": "Hi", "text": "Welcome.", "hours_ago": 40
            }],
            "communities": [{
                "name": "garden", "title": "Garden", "creator": "ann",
                "public_description": "Plants.", "hours_ago": 50, "subscribers": 7,
                "members": ["cy"], "moderators": ["cy"]
            }],
            "posts": [{
                "community": "garden", "author": "ann", "title": "Rain",
                "content": {"text": "At last."}, "flair": "Weather", "hours_ago": 10, "ups": 4, "downs": 1,
                "comments": [{"author": "ann", "text": "Still.", "hours_ago": 9.5}]
            }]
        })
    }

    fn load(start: serde_json::Value) -> Option<Reddit> {
        Reddit::new(serde_json::from_value(start).ok()?).ok()
    }

    #[test]
    fn the_start_is_as_old_at_the_first_event_as_it_says() {
        let mut site = load(start()).unwrap();
        for time in [1_000_000, 2_000_000] {
            site.act("bob", time, Action::Arrive).unwrap();
        }
        assert_eq!(site.posts()[0].created, 1_000_000 - 36_000);
        assert_eq!(site.comments()[0].created, 1_000_000 - 34_200);
        assert_eq!(site.posts()[0].votes.score(), 3);
        assert_eq!(site.communities()[0].subscribers(), 7);
        assert_eq!(site.messages()[0].created, 1_000_000 - 144_000);
        assert_eq!(site.inbox(site.user("cy").unwrap()).len(), 1);
        assert_eq!(site.karma(site.user("ann").unwrap()), (7, 0));
    }

    #[test]
    fn a_branch_shares_until_it_writes_and_keeps_its_own_votes() {
        let mut site = load(start()).unwrap();
        site.act("cy", 100_000, Action::Arrive).unwrap();
        let mut branch = site.clone();
        assert!(core::ptr::eq(site.comments(), branch.comments()));
        let id = Id::Comment(0);
        branch
            .act(
                "cy",
                100_001,
                Action::Vote {
                    id,
                    up: Some(false),
                },
            )
            .unwrap();
        assert_eq!(branch.votes(id).unwrap().of("cy"), Some(false));
        assert_eq!(site.votes(id).unwrap().of("cy"), None);
        assert!(core::ptr::eq(site.posts(), branch.posts()));
        assert_eq!(site.events().len() + 1, branch.events().len());
    }

    #[test]
    fn fixed_time_and_votes_belong_to_the_start() {
        let mut initial = start();
        initial["time"] = 1_000_000.into();
        initial["posts"][0]["votes"] = serde_json::json!({"CY": false});
        initial["posts"][0]["comments"][0]["ups"] = 2.into();
        initial["posts"][0]["comments"][0]["votes"] = serde_json::json!({"cy": true});
        let mut site = load(initial.clone()).unwrap();
        assert!(site.events().is_empty());
        assert_eq!(site.posts()[0].created, 964_000);
        let post = &site.posts()[0].votes;
        assert_eq!((post.score(), post.of("cy")), (3, Some(false)));
        assert_eq!(site.comments()[0].votes.of("cy"), Some(true));
        site.act("cy", 2_000_000, Action::Arrive).unwrap();
        assert_eq!(site.posts()[0].created, 964_000);
        for wrong in [
            serde_json::json!({"nobody": true}),
            serde_json::json!({"cy": true, "u/cy": false}),
        ] {
            initial["posts"][0]["votes"] = wrong;
            assert!(load(initial.clone()).is_none());
        }
        initial["posts"][0]["votes"] = serde_json::json!({"cy": false});
        initial["posts"][0]["downs"] = 0.into();
        assert!(load(initial).is_none());
    }

    #[test]
    fn a_start_can_continue_an_existing_conversation() {
        let mut initial = start();
        let conversation = Id::Conversation(0);
        initial["history"] = serde_json::json!([
            {"user":"sam","time":1_000_000,"action":{"message":{"to":"r/garden","subject":"Help","text":"Question"}}},
            {"user":"ann","time":1_000_001,"action":{"mail":{"reply":{"id":conversation,"text":"Answer","voice":"community"}}}}
        ]);
        let mut site = load(initial).unwrap();
        assert!(site.events().is_empty());
        assert_eq!(site.conversation(conversation).unwrap().entries.len(), 2);
        assert_eq!(site.inbox(site.user("sam").unwrap()).len(), 1);
        site.act("sam", 0, Action::Read).unwrap();
        assert_eq!(site.events()[0].time, 1_000_001);
    }

    #[test]
    fn a_start_that_does_not_fit_is_an_error() {
        for (place, wrong) in [
            ("/users/0/name", "bea".into()),
            ("/users/1/name", "[deleted]".into()),
            ("/users/1/name", "two words".into()),
            ("/messages/0/to", "nowhere".into()),
            ("/messages/0/hours_ago", 61.into()),
            ("/communities/0/members", serde_json::json!(["nowhere"])),
            ("/communities/0/moderators", serde_json::json!(["nowhere"])),
            ("/communities/0/subscribers", 1.into()),
            ("/users/0/hours_ago", 20.into()),
            ("/users/0/hours_ago", 1e300.into()),
            ("/communities/0/name", "no spaces".into()),
            ("/communities/0/subscribers", 0.into()),
            ("/communities/0/hours_ago", (-1).into()),
            ("/posts/0/community", "nowhere".into()),
            ("/posts/0/author", "nobody".into()),
            ("/posts/0/title", "".into()),
            (
                "/posts/0/content",
                serde_json::json!({"picture": "none.jpg"}),
            ),
            ("/posts/0/flair", "".into()),
            ("/posts/0/flair", "x".repeat(65).into()),
            ("/posts/0/ups", 0.into()),
            ("/posts/0/comments/0/hours_ago", 11.into()),
            ("/posts/0/comments/0/text", "".into()),
        ] {
            let mut start = start();
            *start.pointer_mut(place).unwrap() = wrong;
            assert!(load(start).is_none(), "{place}");
        }
        for (place, name) in [
            ("/posts/0", "upvotes"),
            ("/communities/0", "icon"),
            ("/communities/0", "banner"),
        ] {
            let mut start = start();
            start.pointer_mut(place).unwrap()[name] = "none.jpg".into();
            assert!(load(start).is_none(), "{name}");
        }
        assert!(load(start()).is_some());
    }
}
