//! Lookups shared by the Rust reader, pages and API. Positions in the site's
//! lists are permanent, even for a post or comment that was deleted.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use crate::shared::Shared;
use crate::{Comment, Community, DELETED, Id, Reddit, User};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Index {
    pub users: Shared<BTreeMap<String, usize>>,
    pub communities: Shared<BTreeMap<String, usize>>,
    pub discussions: Shared<Vec<Shared<Vec<usize>>>>,
    pub inboxes: Shared<Vec<Shared<Vec<Id>>>>,
    activity: Shared<BTreeMap<String, Activity>>,
}

/// Two sorted time lines give both weekly counts by binary search. A writer
/// counts once if and only if their latest contribution is within the week.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Activity {
    contributions: Vec<i64>,
    writers: BTreeMap<String, i64>,
    latest: Vec<i64>,
}

impl Index {
    /// During loading the times need not be in order. Once the site has
    /// begun, new contributions always come last.
    pub fn contribution(&mut self, community: &str, user: &str, time: i64, origin: Option<i64>) {
        let when = time.saturating_sub(origin.unwrap_or(0));
        let page = self.activity.entry(community.into()).or_default();
        page.contributions.push(when);
        if user == DELETED {
            return;
        }
        let last = page.writers.entry(user.into()).or_insert(i64::MIN);
        if origin.is_some() && when != *last {
            if let Ok(at) = page.latest.binary_search(last) {
                page.latest.remove(at);
            }
            page.latest.push(when);
        }
        *last = (*last).max(when);
    }

    pub fn loaded(&mut self) {
        for activity in self.activity.values_mut() {
            activity.contributions.sort_unstable();
            activity.latest = activity.writers.values().copied().collect();
            activity.latest.sort_unstable();
        }
    }

    pub fn notify(&mut self, place: usize, id: Id) {
        let inbox = &mut self.inboxes[place];
        if inbox.last() != Some(&id) {
            inbox.push(id);
        }
    }
}

impl Reddit {
    pub(crate) fn add_user(&mut self, user: User) {
        self.index
            .users
            .insert(user.name.to_ascii_lowercase(), self.users.len());
        self.index.inboxes.push(Shared::default());
        self.users.push(user);
    }

    pub(crate) fn on_post(&self, post: Id) -> impl DoubleEndedIterator<Item = &Comment> {
        let ids = match post {
            Id::Post(i) => self.index.discussions.get(i),
            _ => None,
        };
        ids.into_iter()
            .flat_map(|ids| ids.iter().map(|&i| &self.comments[i]))
    }

    /// Visitors and contributions over the last seven days.
    pub(crate) fn weekly(&self, community: &Community, now: i64) -> (usize, usize) {
        let outside = community.weekly_visitors as usize;
        let Some(activity) = self.index.activity.get(&community.name) else {
            return (outside, 0);
        };
        let week = now.saturating_sub(7 * 24 * 3600);
        let origin = self.origin.unwrap_or(now);
        let count = |times: &[i64]| {
            times.len() - times.partition_point(|t| t.saturating_add(origin) <= week)
        };
        (
            outside + count(&activity.latest),
            count(&activity.contributions),
        )
    }
}
