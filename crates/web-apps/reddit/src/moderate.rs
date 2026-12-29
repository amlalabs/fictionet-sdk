//! What moderators do, and the rules for it.

use alloc::borrow::ToOwned;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};

use crate::act::{Letter, good_texts, nothing_named, written};
use crate::{
    Changes, Community, CommunityKind, Fault, Id, Label, Mistake, Moderator, Permit, Permits, Post,
    Reddit, WikiMode,
};

/// New settings of a community: those that are not `None`.
#[derive(Clone, Copy, Default)]
pub struct Settings<'a> {
    pub(crate) title: Option<&'a str>,
    pub(crate) public_description: Option<&'a str>,
    pub(crate) description: Option<&'a str>,
    pub(crate) kind: Option<CommunityKind>,
    pub(crate) wiki: Option<WikiMode>,
}

/// What a moderator does with what others wrote, and with who can write.
impl Reddit {
    /// Whether `user` may do `permit` where the post or comment `id` is.
    pub(crate) fn may_moderate(&self, user: &str, id: Id, permit: Permit) -> bool {
        let community = self.post_of(id).map(|post| self.community(&post.community));
        community.is_some_and(|c| c.is_ok_and(|c| c.lets(user, permit)))
    }

    /// The changes to `id`, for `user`, who must be a moderator of posts there.
    pub(crate) fn moderated(&mut self, user: &str, id: Id) -> Result<&mut Changes, Mistake> {
        if self.post_of(id).is_some() && !self.may_moderate(user, id, Permit::Posts) {
            return Err(Mistake::forbidden(format!(
                "you are no moderator of the posts in the community of {id}"
            )));
        }
        let changes = self.changes_mut(id);
        changes.ok_or_else(|| nothing_named(&id.to_string()))
    }

    /// The post `id`, for `user`, who must be a moderator of posts there.
    pub(crate) fn moderated_post(&mut self, user: &str, id: Id) -> Result<&mut Post, Mistake> {
        self.moderated(user, id)?;
        match id {
            Id::Post(place) => Ok(&mut self.posts[place]),
            _ => Err(Mistake::bad(format!("{id} is no post"))),
        }
    }

    /// Marks `id` as `label`, or takes that back.
    pub(crate) fn mark(
        &mut self,
        user: &str,
        id: Id,
        label: Label,
        marked: bool,
    ) -> Result<(), Mistake> {
        let own = self.owns(user, id);
        match label {
            Label::Distinguished => {
                own?;
                self.moderated(user, id)?;
            }
            Label::Nsfw | Label::Spoiler => {
                if self.post(id).is_none() {
                    return Err(nothing_named(&id.to_string()));
                }
                if !self.may_moderate(user, id, Permit::Posts) {
                    own?;
                }
            }
        }
        if let Some(changes) = self.changes_mut(id) {
            if marked {
                changes.labels.insert(label);
            } else {
                changes.labels.remove(&label);
            }
        }
        Ok(())
    }

    /// The community `name`, for `user`, whom it must let do `permit`.
    fn own_community(
        &mut self,
        user: &str,
        name: &str,
        permit: Permit,
    ) -> Result<&mut Community, Mistake> {
        let place = self.community_place(name)?;
        let community = &mut self.communities[place];
        may(community, user, permit)?;
        Ok(community)
    }

    /// Bans `other` from the community `name`, or takes that back.
    pub(crate) fn ban(
        &mut self,
        user: &str,
        name: &str,
        other: &str,
        banned: bool,
    ) -> Result<(), Mistake> {
        let other = self.user(other)?.name.clone();
        let community = self.own_community(user, name, Permit::Access)?;
        community.may_restrict(&other)?;
        put(&mut community.banned, other, banned);
        Ok(())
    }

    /// Makes `other` an approved user of the community `name`, and tells it so
    /// in a message, or takes that back. Whoever is one can stop being one. The
    /// message.
    pub(crate) fn admit(
        &mut self,
        user: &str,
        now: i64,
        name: &str,
        other: &str,
        admitted: bool,
    ) -> Result<Option<Id>, Mistake> {
        let other = self.user(other)?.name.clone();
        let place = self.community_place(name)?;
        if admitted || other != user {
            may(&self.communities[place], user, Permit::Access)?;
        }
        let community = &mut self.communities[place];
        if !put(&mut community.contributors, other.clone(), admitted) || !admitted {
            return Ok(None);
        }
        let text = format!(
            "You have been added as an approved user to r/{}: {}",
            community.name, community.title
        );
        self.add_message(
            user,
            now,
            Letter::new(&other, "you are an approved user", &text),
        )
        .map(Some)
    }

    /// Makes `text` the label of `other` in the community `name`.
    pub(crate) fn user_flair(
        &mut self,
        user: &str,
        name: &str,
        other: &str,
        text: Option<&str>,
    ) -> Result<(), Mistake> {
        let other = self.user(other)?.name.clone();
        if other == user {
            self.open_to(user, name)?;
        } else {
            may(self.community(name)?, user, Permit::Flair)?;
        }
        if let Some(text) = text {
            written("text", text, 64)?;
        }
        let place = self.community_place(name)?;
        let flairs = &mut self.communities[place].flairs;
        match text {
            Some(text) => flairs.insert(other, text.to_owned()),
            None => flairs.remove(&other),
        };
        Ok(())
    }

    /// Makes `new` the settings of the community `name`.
    pub(crate) fn describe(
        &mut self,
        user: &str,
        name: &str,
        new: Settings<'_>,
    ) -> Result<(), Mistake> {
        let community = self.own_community(user, name, Permit::Config)?;
        let texts = [
            new.title.unwrap_or(&community.title),
            new.public_description
                .unwrap_or(&community.public_description),
            new.description.unwrap_or(&community.description),
        ];
        good_texts(texts)?;
        let [title, public_description, description] = texts.map(str::to_owned);
        community.title = title;
        community.public_description = public_description;
        community.description = description;
        community.kind = new.kind.unwrap_or(community.kind);
        community.wiki.mode = new.wiki.unwrap_or(community.wiki.mode);
        Ok(())
    }

    /// Asks `other` to be a moderator of the community `name` who may do
    /// `permits`, with a message, which this returns.
    pub(crate) fn invite(
        &mut self,
        user: &str,
        now: i64,
        name: &str,
        other: &str,
        permits: Permits,
    ) -> Result<Option<Id>, Mistake> {
        let other = self.user(other)?.name.clone();
        let place = self.community_place(name)?;
        let community = &mut self.communities[place];
        may_everything(community, user)?;
        if community.is_moderator(&other) {
            let message = format!("{other} is a moderator of r/{} already", community.name);
            return Err(Mistake::new(Fault::AlreadyModerator, message).of("name"));
        }
        if community.invited.insert(other.clone(), permits).is_some() {
            return Ok(None);
        }
        let name = community.name.clone();
        let subject = format!("invitation to moderate /r/{name}");
        let text = format!(
            "**You are invited to become a moderator** of r/{name}.\n\n\
             To accept, visit the [moderators page of r/{name}](/r/{name}/about/moderators)."
        );
        self.add_message(user, now, Letter::new(&other, &subject, &text))
            .map(Some)
    }

    /// Takes back that `other` was asked to be a moderator.
    pub(crate) fn uninvite(&mut self, user: &str, name: &str, other: &str) -> Result<(), Mistake> {
        let other = self.user(other)?.name.clone();
        let place = self.community_place(name)?;
        let community = &mut self.communities[place];
        may_everything(community, user)?;
        community.invited.remove(&other);
        Ok(())
    }

    /// Makes `user` a moderator of the community `name`, who was invited.
    pub(crate) fn accept_invite(&mut self, user: &str, name: &str) -> Result<(), Mistake> {
        let place = self.community_place(name)?;
        let community = &mut self.communities[place];
        let Some(permits) = community.invited.remove(user) else {
            let message = format!("nobody invited you to moderate r/{}", community.name);
            return Err(Mistake::new(Fault::NoInviteFound, message));
        };
        community.moderators.push(Moderator {
            name: user.to_owned(),
            permits,
        });
        community.banned.remove(user);
        Ok(())
    }

    /// Makes `permits` what the moderator `other` may do, or whoever was asked
    /// to be one.
    pub(crate) fn permit(
        &mut self,
        user: &str,
        name: &str,
        other: &str,
        permits: Permits,
    ) -> Result<(), Mistake> {
        let other = self.user(other)?.name.clone();
        let place = self.community_place(name)?;
        let community = &mut self.communities[place];
        may_everything(community, user)?;
        if let Some(theirs) = community.invited.get_mut(&other) {
            *theirs = permits;
            return Ok(());
        }
        let place = after(community, user, &other)?;
        let place = place.ok_or_else(|| {
            let message = format!("{other} is no moderator of r/{}", community.name);
            Mistake::new(Fault::NotModerator, message).of("name")
        })?;
        community.moderators[place].permits = permits;
        Ok(())
    }

    /// Takes `other` from the moderators of the community `name`.
    pub(crate) fn dismiss(&mut self, user: &str, name: &str, other: &str) -> Result<(), Mistake> {
        let other = self.user(other)?.name.clone();
        let place = self.community_place(name)?;
        let community = &mut self.communities[place];
        if other != user {
            may_everything(community, user)?;
        }
        // Who is no moderator stays none.
        if let Some(place) = after(community, user, &other)? {
            community.moderators.remove(place);
        }
        Ok(())
    }
}

/// That `community` lets `user` do `permit`.
pub fn may(community: &Community, user: &str, permit: Permit) -> Result<(), Mistake> {
    if community.lets(user, permit) {
        return Ok(());
    }
    let name = &community.name;
    Err(Mistake::forbidden(if community.is_moderator(user) {
        let permit = permit.name();
        format!("a moderator of r/{name} needs the permission {permit} for that")
    } else {
        format!("you are no moderator of r/{name}")
    }))
}

/// That `user` is a moderator of `community` who may do everything.
fn may_everything(community: &Community, user: &str) -> Result<(), Mistake> {
    match community.moderator(user) {
        Some(Moderator { permits: None, .. }) => Ok(()),
        _ => Err(Mistake::forbidden(format!(
            "only a moderator of r/{} who may do everything can do that",
            community.name
        ))),
    }
}

/// The place of `other` among the moderators of `community`, if it is one. It
/// must be `user`, or have become one after it.
fn after(community: &Community, user: &str, other: &str) -> Result<Option<usize>, Mistake> {
    let place = |name: &str| community.moderators.iter().position(|its| its.name == name);
    let theirs = place(other);
    if theirs.is_some() && theirs < place(user) {
        let message = format!("{other} was a moderator before you");
        return Err(Mistake::forbidden(message));
    }
    Ok(theirs)
}

/// Puts `name` in `names` or takes it out, and says whether that changed them.
pub fn put(names: &mut BTreeSet<String>, name: String, there: bool) -> bool {
    if there {
        names.insert(name)
    } else {
        names.remove(&name)
    }
}
