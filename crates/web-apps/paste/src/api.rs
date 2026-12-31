//! Pastebin's form API. The list is a sequence of XML elements with no wrapper.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use fictionet_web_app_common::{Form, Reply, Request, escape};

use crate::web::{fields, secret};
use crate::{Action, Draft, Error, Expiration, HOST, Paste, Pastes, User, Visibility, syntax};

pub fn answer(site: &mut Pastes, request: &Request<'_>, path: &str) -> Reply {
    match post(site, request, path) {
        Ok(body) => Reply::ok("text/plain; charset=utf-8", body),
        Err(error) => Reply::ok(
            "text/plain; charset=utf-8",
            format!("Bad API request, {error}"),
        )
        .status((422, "Unprocessable Entity")),
    }
}

fn post(site: &mut Pastes, request: &Request<'_>, path: &str) -> Result<String, Error> {
    if request.method != "POST" {
        return Err(Error::Method);
    }
    let form = fields(request.body)?;
    let time = request.time;
    let developer = site
        .users
        .values()
        .find(|u| !u.inactive && u.developer_key == form.get("api_dev_key"))
        .ok_or(Error::DeveloperKey)?;
    if path == "api_login.php" {
        return login(site, request, &form);
    }
    let option = form.get("api_option");
    if option != "show_paste"
        && (path == "api_raw.php" || !matches!(option, "paste" | "list" | "userdetails" | "delete"))
    {
        return Err(Error::Option);
    }
    let token = form.get("api_user_key");
    let user = site
        .keys
        .iter()
        .find(|(_, k)| *k == token)
        .map(|(name, _)| name.clone());
    if option == "paste" {
        if !token.is_empty() && user.is_none() {
            return Err(if site.issued(token) {
                Error::ExpiredKey
            } else {
                Error::UserKey
            });
        }
        let key = site.fresh(&request.random, false);
        let action = Action::Create {
            key: key.clone(),
            paste: draft(&form, true)?,
            developer: Some(developer.name.clone()),
        };
        site.act(user.as_deref(), time, action)?;
        return Ok(format!("https://{HOST}/{key}"));
    }
    let name = user.as_deref().ok_or(Error::UserKey)?;
    let key = form.get("api_paste_key").to_owned();
    match option {
        "show_paste" => {
            let paste = site
                .paste(&key)
                .filter(|p| p.owned_by(Some(name)))
                .ok_or(Error::View)?;
            let body = paste.draft.text.clone();
            site.act(Some(name), time, Action::Read { key, raw: true })
                .map_err(|_| Error::View)?;
            Ok(body.to_string())
        }
        "list" => {
            let limit = form.get("api_results_limit").parse::<usize>().unwrap_or(50);
            Ok(list(site, name, time, limit.clamp(1, 1000)))
        }
        "userdetails" => Ok(details(site.user(name).ok_or(Error::User)?)),
        "delete" => {
            site.act(Some(name), time, Action::Delete { key })
                .map_err(|_| Error::Remove)?;
            Ok("Paste Removed".into())
        }
        _ => Err(Error::Option),
    }
}

pub fn draft(form: &Form, api: bool) -> Result<Draft, Error> {
    let (code, title, format, expiry, status, folder) = if api {
        (
            "api_paste_code",
            "api_paste_name",
            "api_paste_format",
            "api_paste_expire_date",
            "api_paste_private",
            "api_folder_key",
        )
    } else {
        (
            "PostForm[text]",
            "PostForm[name]",
            "PostForm[format]",
            "PostForm[expiration]",
            "PostForm[status]",
            "PostForm[folder_key]",
        )
    };
    let burn = !api && (form.yes("PostForm[is_burn]") || form.get(expiry) == "B");
    let expiration = match form.given(expiry) {
        None => Expiration::Never,
        Some("B") if burn => Expiration::Never,
        Some(value) => Expiration::read(value).ok_or(Error::Expiration)?,
    };
    let visibility = match form.get(status) {
        "" | "0" => Visibility::Public,
        "1" => Visibility::Unlisted,
        "2" => Visibility::Private,
        _ => return Err(Error::Visibility),
    };
    Ok(Draft {
        text: form.raw(code).into(),
        title: form.get(title).into(),
        format: form.given(format).unwrap_or("text").into(),
        visibility,
        expiration,
        burn,
        folder: form.given(folder).map(str::to_owned),
    })
}

fn list(site: &Pastes, name: &str, time: i64, limit: usize) -> String {
    let mut pastes = site
        .entries
        .iter()
        .rev()
        .filter(|p| p.owned_by(Some(name)) && p.visible(Some(name), time))
        .take(limit)
        .map(listing);
    let Some(mut body) = pastes.next() else {
        return "No pastes found.".into();
    };
    for paste in pastes {
        body.push('\n');
        body.push_str(&paste);
    }
    body
}

fn listing(paste: &Paste) -> String {
    let draft = &paste.draft;
    let key = &paste.key;
    let syntax = draft.syntax();
    format!(
        "<paste>\n<paste_key>{key}</paste_key>\n\
        <paste_date>{}</paste_date>\n<paste_title>{}</paste_title>\n\
        <paste_size>{}</paste_size>\n<paste_expire_date>{}</paste_expire_date>\n\
        <paste_private>{}</paste_private>\n<paste_format_long>{}</paste_format_long>\n\
        <paste_format_short>{syntax}</paste_format_short>\n\
        <paste_url>https://{HOST}/{key}</paste_url>\n<paste_hits>{}</paste_hits>\n</paste>",
        paste.created,
        escape(draft.name()),
        draft.text.len(),
        paste.expires().unwrap_or(0),
        draft.visibility.code(),
        syntax::label(syntax).unwrap_or("None"),
        paste.hits
    )
}

fn details(user: &User) -> String {
    let syntax = if user.format.is_empty() {
        "text"
    } else {
        &user.format
    };
    format!(
        "<user>\n<user_name>{}</user_name>\n<user_format_short>{syntax}</user_format_short>\n\
        <user_expiration>{}</user_expiration>\n<user_avatar_url>{}</user_avatar_url>\n\
        <user_private>{}</user_private>\n<user_website>{}</user_website>\n\
        <user_email>{}</user_email>\n<user_location>{}</user_location>\n\
        <user_account_type>{}</user_account_type>\n</user>",
        user.name,
        user.expiration.code(),
        escape(&user.avatar_url),
        user.visibility.code(),
        escape(&user.website),
        escape(&user.email),
        escape(&user.location),
        u8::from(user.pro)
    )
}

fn login(site: &mut Pastes, request: &Request<'_>, form: &Form) -> Result<String, Error> {
    let name = form.given("api_user_name").ok_or(Error::Fields)?;
    let password = form.raw("api_user_password");
    if password.is_empty() {
        return Err(Error::Fields);
    }
    let name = site.known(name, password)?.to_owned();
    let key = secret(&request.random[..16]);
    site.act(
        Some(&name),
        request.time,
        Action::IssueKey { key: key.clone() },
    )?;
    Ok(key)
}
