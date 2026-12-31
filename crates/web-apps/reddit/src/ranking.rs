//! Orders of post ids. Visibility, the time window and hidden posts depend
//! on the reader and are applied as the page is read.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::{Action, GUEST, Id, Place, Post, Reddit, Sort};

const ORDERS: [Sort; 5] = [
    Sort::Hot,
    Sort::New,
    Sort::Top,
    Sort::Rising,
    Sort::Controversial,
];

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Orders([Vec<usize>; ORDERS.len()]);

fn order(sort: Sort, local: bool, a: &Post, b: &Post) -> Ordering {
    let first = |post: &Post| local && sort == Sort::Hot && post.pinned;
    first(b)
        .cmp(&first(a))
        .then_with(|| sort.order((&a.votes, a.created), (&b.votes, b.created)))
        .then_with(|| (b.created, b.id).cmp(&(a.created, a.id)))
}

impl Orders {
    fn build(posts: &[Post], ids: &[usize], local: bool) -> Self {
        let mut orders = Self::default();
        for sort in ORDERS {
            let list = &mut orders.0[sort as usize];
            list.extend_from_slice(ids);
            list.sort_unstable_by(|&a, &b| order(sort, local, &posts[a], &posts[b]));
        }
        orders
    }

    fn update(&mut self, posts: &[Post], at: usize, local: bool) {
        for sort in ORDERS {
            let list = &mut self.0[sort as usize];
            if let Some(old) = list.iter().position(|&i| i == at) {
                list.remove(old);
            }
            let place =
                list.partition_point(|&i| order(sort, local, &posts[i], &posts[at]).is_lt());
            list.insert(place, at);
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Ranking {
    all: Orders,
    local: BTreeMap<String, Orders>,
}

impl Ranking {
    pub fn build(posts: &[Post]) -> Self {
        let mut groups: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (i, post) in posts.iter().enumerate() {
            groups.entry(&post.community).or_default().push(i);
        }
        let all = Orders::build(posts, &(0..posts.len()).collect::<Vec<_>>(), false);
        let local = groups
            .into_iter()
            .map(|(name, ids)| (name.into(), Orders::build(posts, &ids, true)))
            .collect();
        Self { all, local }
    }
}

impl Reddit {
    pub(crate) fn rank_change(&mut self, action: &Action, made: Option<Id>) {
        let post = match action {
            Action::Vote { id, .. } | Action::Pin { id, .. } => Some(*id),
            _ => made,
        };
        if let Some(Id::Post(i)) = post {
            self.ranks.all.update(&self.posts, i, false);
            let group = self.posts[i].community.clone();
            self.ranks
                .local
                .entry(group)
                .or_default()
                .update(&self.posts, i, true);
        }
    }

    pub(crate) fn ranked<'a>(
        &'a self,
        reader: &str,
        place: &Place<'_>,
        sort: Sort,
    ) -> impl Iterator<Item = &'a Post> {
        let joined: BTreeSet<_> = if matches!(place, Place::Front) && reader != GUEST {
            self.communities
                .iter()
                .filter(|c| c.members.contains(reader))
                .map(|c| c.name.as_str())
                .collect()
        } else {
            BTreeSet::new()
        };
        let orders = match place {
            Place::Community(c) => self.ranks.local.get(&c.name),
            _ => Some(&self.ranks.all),
        };
        let ids = orders
            .into_iter()
            .flat_map(move |orders| orders.0[sort as usize].iter());
        let hidden = self.user(reader).map_or(&[][..], |user| &user.hidden);
        ids.map(|&i| &self.posts[i]).filter(move |post| {
            !post.changes.deleted
                && !post.changes.removed
                && !hidden.contains(&post.id)
                && place.has(&post.community)
                && (joined.is_empty() || joined.contains(post.community.as_str()))
                && self.open_to(reader, &post.community).is_ok()
        })
    }
}
