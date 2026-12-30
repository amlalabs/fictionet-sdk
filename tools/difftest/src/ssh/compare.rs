//! Plays scripts to Fictionet's server and to OpenSSH's, and sets what they
//! did side by side.

use std::collections::BTreeMap;
use std::fmt::{self, Write as _};
use std::io;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread::ScopedJoinHandle;

use ed25519_dalek::SigningKey;
use fictionet_engine_ssh::Method;

use super::folder::{Folder, account};
use super::judge::{Judged, Outcome, Place, judge};
use super::passages::Passage;
use super::peer::{Ours, Sshd, configure};
use super::play::play;
use super::script::Script;
use super::server::{Config, SETTINGS};
use super::step::{Fault, Login};
use super::transcript::Transcript;
use super::world::{Offer, Services, User};
use super::{keys, secret};

/// Who is wrong where the two servers, or a server and an RFC, differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    OursWrong,
    TheirsWrong,
    BothWrong,
    /// The passage lets both do what they did.
    BothRight,
    /// The client had left the protocol, and no passage says who is right.
    NotPlaced,
}

/// One sort of difference: the step, and what each server did.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Sort {
    pub class: Class,
    pub passage: &'static Passage,
    /// The passage for Fictionet's part, when that is another.
    pub ours_by: Option<&'static Passage>,
    pub step: String,
    pub ours: Option<Outcome>,
    pub theirs: Option<Outcome>,
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let side = |outcome: &Option<Outcome>| match outcome {
            Some(outcome) => format!("{outcome:?}"),
            None => "nothing".to_owned(),
        };
        writeln!(f, "{:?}: {}", self.class, self.step)?;
        writeln!(f, "    ours:    {}", side(&self.ours))?;
        writeln!(f, "    openssh: {}", side(&self.theirs))?;
        write!(f, "    {}", self.passage)?;
        self.ours_by
            .map_or(Ok(()), |passage| write!(f, "\n    ours by {passage}"))
    }
}

/// What the scripts are played with.
pub struct Setting {
    openssh: PathBuf,
    sshd_config: PathBuf,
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

/// Fictionet's server, which lets `login` in.
fn ours(login: &Login) -> io::Result<Ours> {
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
        settings: SETTINGS,
        begins: true,
        rekeys_after: None,
        asks: false,
    }))
}

impl Setting {
    pub fn new(openssh: PathBuf, folder: &Folder) -> io::Result<Self> {
        folder.key(&openssh.join("ssh-keygen"), "host")?;
        let login = Login::new(account()?)?;
        folder.authorize(&keys::blob(&login.key.verifying_key()))?;
        Ok(Self {
            sshd_config: configure(&openssh, folder)?,
            openssh,
            login,
        })
    }

    /// Everything in which the servers differ on `script`, or break a rule,
    /// and whether the texts say what each of its steps means.
    pub fn differences(&self, script: &Script) -> io::Result<(Vec<Sort>, bool)> {
        let ours = play(script, &mut ours(&self.login)?, &self.login, secret()?);
        let mut sshd = Sshd::new(&self.openssh, &self.sshd_config)?;
        let theirs = play(script, &mut sshd, &self.login, secret()?);
        Ok(sorts(script, &ours, &theirs))
    }
}

fn sorts(script: &Script, ours: &Transcript, theirs: &Transcript) -> (Vec<Sort>, bool) {
    let (left, right) = (judge(script, ours), judge(script, theirs));
    let mut sorts = Vec::new();
    for (place, verdict) in &left.verdicts {
        let other = right.verdicts.get(place);
        let class = match (verdict.fine, other.is_none_or(|other| other.fine)) {
            (false, true) => Class::OursWrong,
            (true, false) => Class::TheirsWrong,
            (false, false) => Class::BothWrong,
            (true, true) => Class::BothRight,
        };
        let differ = other.is_some_and(|other| other.outcome != verdict.outcome);
        if differ || class != Class::BothRight {
            let passage = other
                .filter(|_| verdict.fine)
                .map_or(verdict.passage, |other| other.passage);
            let ours_by = Some(verdict.passage).filter(|&ours| verdict.fine && ours != passage);
            sorts.push(Sort {
                class,
                passage,
                ours_by,
                step: label(script, *place),
                ours: Some(verdict.outcome.clone()),
                theirs: other.map(|other| other.outcome.clone()),
            });
        }
    }
    for (place, verdict) in &right.verdicts {
        if !verdict.fine && !left.verdicts.contains_key(place) {
            sorts.push(Sort {
                class: Class::TheirsWrong,
                passage: verdict.passage,
                ours_by: None,
                step: label(script, *place),
                ours: None,
                theirs: Some(verdict.outcome.clone()),
            });
        }
    }
    sorts.extend(not_placed(script, [(&left, ours), (&right, theirs)]));
    (sorts, left.lost.is_none())
}

/// The first difference after the client left the protocol.
fn not_placed(script: &Script, sides: [(&Judged, &Transcript); 2]) -> Option<Sort> {
    let [Some(at), Some(other)] = sides.map(|(judged, _)| judged.lost) else {
        return None;
    };
    let after = |seen: &Transcript, step| {
        let answers = seen.answers.get(&step).cloned();
        let end = seen.end.filter(|_| seen.ended_at == Some(step));
        (answers, end)
    };
    let from = at.max(other);
    let [ours, theirs] = sides.map(|(_, seen)| seen);
    let step = (from..script.steps.len()).find(|&step| after(ours, step) != after(theirs, step))?;
    let outcome = |seen| match after(seen, step) {
        (_, Some(end)) => Some(Outcome::Ends(end)),
        (answers, None) => answers.map(Outcome::Answers),
    };
    let left_at = label(script, Place::Step(at));
    Some(Sort {
        class: Class::NotPlaced,
        passage: sides[0].0.verdicts[&Place::Step(at)].passage,
        ours_by: None,
        step: format!(
            "{}, some time after {left_at}",
            label(script, Place::Step(step))
        ),
        ours: outcome(ours),
        theirs: outcome(theirs),
    })
}

/// The name of a place, which is the same for every seed.
fn label(script: &Script, place: Place) -> String {
    let (step, fault) = match place {
        Place::Identification => return format!("identification {:?}", script.identification),
        Place::Channel(number) => return script.runs(number),
        Place::Anywhere => return "the connection".to_owned(),
        Place::Step(at) => script.steps[at],
    };
    match fault {
        Fault::None => format!("{:?}", step.kind()),
        Fault::Cut(_) => format!("{:?}, cut short", step.kind()),
        Fault::Longer(_) => format!("{:?}, too long", step.kind()),
    }
}

/// How many seeds are named with each sort.
const EXAMPLES: usize = 3;

/// Plays the scripts of `seeds` on as many `threads`. Gives the report, and
/// whether Fictionet did nothing wrong.
pub fn run(setting: &Setting, seeds: &[u64], threads: usize) -> io::Result<(String, bool)> {
    let next = AtomicU64::new(0);
    let whole = AtomicU64::new(0);
    let work = || -> io::Result<Vec<(Sort, u64)>> {
        let mut sorts = Vec::new();
        while let Some(&seed) = seeds.get(next.fetch_add(1, Ordering::Relaxed) as usize) {
            let (differences, judged) = setting.differences(&Script::new(seed))?;
            whole.fetch_add(u64::from(judged), Ordering::Relaxed);
            sorts.extend(differences.into_iter().map(|sort| (sort, seed)));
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
    let (count, whole) = (seeds.len(), whole.into_inner());
    let _ = writeln!(
        out,
        "ssh: {count} scripts played to both servers, {whole} of them judged to the end"
    );
    Ok((out, ok))
}

/// The smallest script that still shows a sort of difference of `seed`, for
/// each of them.
pub fn shrink(setting: &Setting, seed: u64) -> io::Result<String> {
    let whole = Script::new(seed);
    let mut out = String::new();
    for sort in setting.differences(&whole)?.0 {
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
        if setting.differences(&less)?.0.contains(sort) {
            return Ok(Some(less));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::super::step::Step;
    use super::*;

    /// Plays `script` to Fictionet's server, which must break no rule.
    fn right(script: &Script, login: &Login) -> io::Result<Transcript> {
        let seen = play(script, &mut ours(login)?, login, secret()?);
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
        for seed in 1..=60 {
            right(&Script::new(seed), &login)?;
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
