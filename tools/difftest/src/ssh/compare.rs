//! Plays scripts to Fictionet's server and to others, and sets what they did
//! side by side.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread::ScopedJoinHandle;

use base64::Engine as _;
use base64::prelude::BASE64_STANDARD;
use ed25519_dalek::SigningKey;
use fictionet_engine_ssh::{Method, Settings};

use super::folder::Folder;
use super::judge::{failures, judge};
use super::peer::Ours;
use super::play::play;
use super::rivals::Rival;
use super::rules::ATTEMPTS;
use super::script::Script;
use super::server::{Config, SETTINGS};
use super::sorts::{Class, Played, Sort, sorts};
use super::step::Login;
use super::transcript::Transcript;
use super::wall::{Account, Wall};
use super::world::{Offer, Services, User};
use super::{keys, secret};

/// What the scripts are played with.
pub struct Setting {
    wall: Wall,
    rivals: Vec<Rival>,
    login: Login,
}

impl Login {
    fn new(user: String) -> io::Result<Self> {
        Ok(Self {
            user,
            key: SigningKey::from_bytes(&secret()?),
            stranger: SigningKey::from_bytes(&secret()?),
        })
    }
}

/// Fictionet's server, which lets `login` in and `max_failures` logins fail.
fn ours(login: &Login, max_failures: u64) -> io::Result<Ours> {
    let user = User {
        name: login.user.clone(),
        keys: vec![keys::blob(&login.key.verifying_key())],
        password: secret()?.to_vec(),
        plans: vec![vec![Method::Publickey], vec![Method::Password]],
    };
    Ok(Ours::new(Config {
        services: Services {
            offer: Offer::all(),
            user,
            secret: secret()?,
        },
        settings: Settings {
            max_failures,
            channel_limit: 16,
            ..SETTINGS
        },
        begins: true,
        rekeys_after: None,
        asks: false,
    }))
}

/// The folder in the run's own that the other servers see.
const FILES: &str = "servers";

impl Setting {
    /// The servers that were built in the folders `openssh` and `dropbear`.
    pub fn new(openssh: PathBuf, dropbear: Option<PathBuf>, folder: &Folder) -> io::Result<Self> {
        let files = folder.file(FILES);
        std::fs::create_dir(&files)?;
        let account = Account::new()?;
        let login = Login::new(account.name.clone())?;
        let key = BASE64_STANDARD.encode(keys::blob(&login.key.verifying_key()));
        std::fs::write(
            files.join("authorized_keys"),
            format!("ssh-ed25519 {key}\n"),
        )?;
        let mut rivals = vec![Rival::openssh(openssh, folder, FILES)?];
        if let Some(dropbear) = dropbear {
            rivals.push(Rival::dropbear(dropbear, folder, FILES)?);
        }
        Ok(Self {
            wall: Wall::new(account, files)?,
            rivals,
            login,
        })
    }

    /// Plays `script` to every server that has its algorithms.
    fn play(&self, script: &Script) -> io::Result<Difference> {
        let played = |name, seen: Transcript| Played {
            name,
            judged: judge(script, &seen),
            seen,
        };
        let mut ours = ours(&self.login, ATTEMPTS)?;
        let ours = play(script, &mut ours, &self.login, secret()?);
        let mut all = vec![played("ours", ours)];
        for rival in self.rivals.iter().filter(|rival| rival.has(script.suite)) {
            let mut server = rival.start(&self.wall)?;
            let theirs = play(script, &mut server, &self.login, secret()?);
            all.push(played(rival.name, theirs));
        }
        let whole = all[0].judged.lost.is_none();
        Ok(Difference {
            sorts: sorts(script, &all),
            whole,
            ended: whole && all[0].seen.ended_at.is_some(),
        })
    }
}

/// What came of one script.
struct Difference {
    /// Everything in which the servers differ, or break a rule.
    sorts: Vec<Sort>,
    /// Whether the texts say what each step means that Fictionet's server got.
    whole: bool,
    /// Whether it ended the connection at one of those.
    ended: bool,
}

/// Whether `script` goes on where a server may have ended the connection for the
/// failed logins, but does not have to.
fn may_end(script: &Script) -> bool {
    let (sure, all) = failures(script);
    sure <= ATTEMPTS && all > ATTEMPTS
}

/// Whether it goes on where every server has to have ended it.
fn must_end(script: &Script) -> bool {
    failures(script).0 > ATTEMPTS
}

/// How many seeds are named with each sort.
const EXAMPLES: usize = 3;

/// Plays the scripts of `seeds` on as many `threads`. Gives the report, and
/// whether Fictionet did nothing wrong.
pub fn run(setting: &Setting, seeds: &[u64], threads: usize) -> io::Result<(String, bool)> {
    let next = AtomicU64::new(0);
    let (whole, ended) = (AtomicU64::new(0), AtomicU64::new(0));
    let work = || -> io::Result<Vec<(Sort, u64)>> {
        let mut sorts = Vec::new();
        while let Some(&seed) = seeds.get(next.fetch_add(1, Ordering::Relaxed) as usize) {
            let found = setting.play(&Script::new(seed))?;
            whole.fetch_add(u64::from(found.whole), Ordering::Relaxed);
            ended.fetch_add(u64::from(found.ended), Ordering::Relaxed);
            sorts.extend(found.sorts.into_iter().map(|sort| (sort, seed)));
        }
        Ok(sorts)
    };
    let sorts: io::Result<Vec<_>> = std::thread::scope(|scope| {
        #[allow(clippy::needless_collect, reason = "spawn all, then join")]
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        let join = |worker: ScopedJoinHandle<'_, _>| worker.join().expect("plays scripts");
        workers.into_iter().map(join).collect()
    });
    let mut found: BTreeMap<Sort, Vec<u64>> = BTreeMap::new();
    for (sort, seed) in sorts?.into_iter().flatten() {
        found.entry(sort).or_default().push(seed);
    }
    let mut out = String::new();
    let mut ok = true;
    for (sort, mut seeds) in found {
        ok &= !matches!(sort.class, Class::OursWrong | Class::BothWrong);
        let count = seeds.len();
        seeds.sort_unstable();
        seeds.truncate(EXAMPLES);
        let _ = writeln!(out, "ssh: {sort}\n    {count} times, seeds {seeds:?}");
    }
    let _ = writeln!(
        out,
        "ssh: {} scripts, {} of them judged to the end, which for {} was where Fictionet's \
         server ended the connection",
        seeds.len(),
        whole.into_inner(),
        ended.into_inner(),
    );
    let count = |of: fn(&Script) -> bool| {
        let scripts = seeds.iter().map(|&seed| Script::new(seed));
        scripts.filter(of).count()
    };
    let _ = writeln!(
        out,
        "ssh: {} of them have a change up to the login\n\
         ssh: {} of them go on after more than {ATTEMPTS} failed logins that a server may count\n\
         ssh: {} of them go on after more than {ATTEMPTS} that every server has to count",
        count(|script| script.early),
        count(may_end),
        count(must_end),
    );
    for rival in &setting.rivals {
        let played = |&&seed: &&u64| rival.has(Script::new(seed).suite);
        let count = seeds.iter().filter(played).count();
        let _ = writeln!(out, "ssh: {count} of them played to {} too", rival.name);
    }
    Ok((out, ok))
}

/// The smallest script that still shows a sort of difference of `seed`, for
/// each of them.
pub fn shrink(setting: &Setting, seed: u64) -> io::Result<String> {
    let whole = Script::new(seed);
    let mut out = String::new();
    for sort in setting.play(&whole)?.sorts {
        let mut script = whole.clone();
        while let Some(less) = smaller(setting, &script, &sort)? {
            script = less;
        }
        let _ = writeln!(out, "ssh: seed {seed}: {sort}\n    {script:?}");
    }
    Ok(out)
}

fn smaller(setting: &Setting, script: &Script, sort: &Sort) -> io::Result<Option<Script>> {
    for less in script.smaller() {
        if setting.play(&less)?.sorts.contains(sort) {
            return Ok(Some(less));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::super::judge::Verdict;
    use super::super::passages::AUTH_ATTEMPTS;
    use super::super::step::{Fault, Step};
    use super::*;

    /// Plays `script` to Fictionet's server, which must break no rule.
    fn right(script: &Script, login: &Login) -> io::Result<Transcript> {
        let seen = play(script, &mut ours(login, ATTEMPTS)?, login, secret()?);
        for (place, verdict) in judge(script, &seen).verdicts {
            let outcome = &verdict.outcome;
            assert!(
                verdict.fine,
                "{script:?}, {place:?}: {outcome:?}, {}",
                verdict.passage
            );
        }
        Ok(seen)
    }

    #[test]
    fn fictionet_keeps_to_the_rules() -> io::Result<()> {
        let login = Login::new("someone".to_owned())?;
        for seed in 1..=500 {
            right(&Script::new(seed), &login)?;
        }
        Ok(())
    }

    /// Every script that goes on long enough finds a server that lets any
    /// number of logins fail.
    #[test]
    fn a_server_without_a_limit_is_found() -> io::Result<()> {
        let login = Login::new("someone".to_owned())?;
        let scripts: Vec<_> = (1..=500).map(Script::new).filter(must_end).collect();
        assert_ne!(scripts.len(), 0);
        for script in scripts {
            let seen = play(&script, &mut ours(&login, u64::MAX)?, &login, secret()?);
            let verdicts = judge(&script, &seen).verdicts;
            let wrong = |verdict: &Verdict| !verdict.fine && verdict.passage == AUTH_ATTEMPTS;
            assert!(verdicts.values().any(wrong), "{script:?}");
        }
        Ok(())
    }

    /// The exchange is never finished, so only the client's KEXINIT can bring
    /// the answer.
    #[test]
    fn an_early_unknown_message_is_answered_without_strict_exchange() -> io::Result<()> {
        let login = Login::new("someone".to_owned())?;
        for strict in [false, true] {
            let kexinit = Step::KexInit {
                strict,
                follows: false,
                lacks: None,
            };
            let mut script = Script::new(1);
            script.steps = [Step::Unknown(15), kexinit]
                .map(|step| (step, Fault::None))
                .to_vec();
            let seen = right(&script, &login)?;
            assert_eq!(seen.unimplemented.contains(&0), !strict);
        }
        Ok(())
    }
}
