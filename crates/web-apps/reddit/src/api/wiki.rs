//! The wiki of a community, for programs.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use serde_json::{Value, json};

use super::show::{Show, listing, seconds};
use super::take::{community, user};
use crate::find::{Thing, page_size};
use crate::wiki::{Revision, WikiPage, page_name, wiki_page};
use crate::{Action, Community, Fault, Mistake, Permit, WikiChange, WikiLevel};
use fictionet_web_app_common::Form;

/// The answer to a GET of the wiki of the community `name`, at `path` in it.
pub fn get(show: &Show<'_>, name: &str, path: &[&str], query: &Form) -> Result<Value, Mistake> {
    let Show { site, reader, .. } = *show;
    let community = site.wiki_of(reader, name)?;
    Ok(match path {
        ["pages"] => {
            let all = community.lets(reader, Permit::Wiki);
            let pages = community.wiki.pages.iter();
            let pages = pages.filter(|(_, page)| all || !page.unlisted);
            let names: Vec<_> = pages.map(|(name, _)| name).collect();
            json!({ "kind": "wikipagelisting", "data": names })
        }
        ["revisions"] => {
            let pages = community.wiki.pages.iter();
            let pages = pages.filter(|(name, _)| wiki_page(reader, community, name).is_ok());
            revisions(show, pages, query)
        }
        ["revisions", page @ ..] => {
            let name = page_name(&page.join("/"))?;
            let page = wiki_page(reader, community, &name)?;
            revisions(show, [(&name, page)].into_iter(), query)
        }
        ["discussions", page @ ..] => {
            let name = page_name(&page.join("/"))?;
            wiki_page(reader, community, &name)?;
            let posts = site.talk_of(reader, community, &name).into_iter();
            show.children(posts.filter_map(|id| show.seen(id)))
        }
        ["settings", page @ ..] => {
            site.moderated_by(reader, name, Permit::Wiki)?;
            settings(show, community, &page_name(&page.join("/"))?)?
        }
        page => {
            let name = page_name(&page.join("/"))?;
            let page = wiki_page(reader, community, &name)?;
            let revision = match query.get("v") {
                "" => page.last(),
                id => page.revision(id),
            };
            let revision =
                revision.ok_or_else(|| Mistake::missing("the page has no such revision"))?;
            let html = show.html(&revision.text);
            json!({
                "kind": "wikipage",
                "data": {
                    "content_md": revision.text,
                    "content_html": html.replacen("class=\"md\"", "class=\"md wiki\"", 1),
                    "may_revise": community.may_revise(reader, &name),
                    "reason": revision.reason,
                    "revision_by": author(show, revision),
                    "revision_date": show.site.date_at(show.now, revision.created),
                    "revision_id": revision.id,
                },
            })
        }
    })
}

/// Who can write the page `name`.
pub fn settings(show: &Show<'_>, community: &Community, name: &str) -> Result<Value, Mistake> {
    let page = wiki_page(show.reader, community, name)?;
    let editors = page
        .editors
        .iter()
        .filter_map(|name| show.site.user(name).ok());
    let editors: Vec<_> = editors.map(|user| show.thing(Thing::User(user))).collect();
    let level = WikiLevel::ALL.iter().position(|its| *its == page.level);
    Ok(json!({
        "kind": "wikipagesettings",
        "data": { "permlevel": level, "editors": editors, "listed": !page.unlisted },
    }))
}

fn author(show: &Show<'_>, revision: &Revision) -> Option<Value> {
    let user = show.site.user(&revision.author).ok()?;
    Some(show.thing(Thing::User(user)))
}

/// What `pages` ever were, the newest first.
fn revisions<'a>(
    show: &Show<'_>,
    pages: impl Iterator<Item = (&'a String, &'a WikiPage)>,
    query: &Form,
) -> Value {
    let all =
        pages.flat_map(|(name, page)| page.revisions.iter().rev().map(move |its| (name, its)));
    let mut all: Vec<_> = all.collect();
    all.sort_by_key(|(_, revision)| core::cmp::Reverse(revision.created));
    let after = query.get("after").trim_start_matches("WikiRevision_");
    let start = all.iter().position(|(_, its)| its.id == after);
    let start = start.map_or(0, |place| place + 1);
    let limit = page_size(query);
    let shown = all.iter().skip(start).take(limit);
    let children = shown.map(|(page, revision)| {
        json!({
            "id": revision.id,
            "page": page,
            "timestamp": seconds(show.site.date_at(show.now, revision.created)),
            "reason": revision.reason,
            "revision_hidden": false,
            "author": author(show, revision),
        })
    });
    let children: Vec<_> = children.collect();
    let end = start + limit;
    let next = all.get(end - 1).filter(|_| all.len() > end);
    let mut answer = listing(children, None, None);
    answer["data"]["after"] = json!(next.map(|(_, its)| format!("WikiRevision_{}", its.id)));
    answer
}

/// What a POST to `/api/wiki/` and `name` asks for.
pub fn action(name: &str, form: &Form) -> Result<Action, Mistake> {
    let page = form.get("page").to_owned();
    let some = |name: &str| form.given(name).map(str::to_owned);
    let change = match name {
        "edit" => WikiChange::Edit {
            page,
            text: form.text("content").to_owned(),
            reason: some("reason"),
            previous: some("previous"),
        },
        "revert" => WikiChange::Revert {
            page,
            revision: form.get("revision").to_owned(),
        },
        "alloweditor/add" | "alloweditor/del" => WikiChange::Editor {
            page,
            user: user(form, "username")?,
            allowed: name == "alloweditor/add",
        },
        "settings" => {
            let level = form.get("permlevel").parse().ok();
            let level = level.and_then(|level: usize| WikiLevel::ALL.get(level));
            let level = level.ok_or_else(|| {
                Mistake::new(Fault::InvalidOption, "permlevel is 0, 1 or 2").of("permlevel")
            })?;
            WikiChange::Protect {
                page,
                level: *level,
                listed: form.yes("listed"),
            }
        }
        _ => return Err(Mistake::missing(format!("there is no /api/wiki/{name}"))),
    };
    Ok(Action::Wiki {
        community: community(form)?,
        change,
    })
}
