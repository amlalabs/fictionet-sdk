//! Procs whose every step is the explorer's choice among the core's
//! primitives.

use std::task::Poll;
use std::time::Duration;

use fictionet::Packet;
use fictionet::world::{AskId, Basis, BudgetId, Charge, Env, LinkEnd, Rebase, Step};
use fictionet_buf::Fork;

use super::{Part, Seen, one_packet};

/// The times a free proc may sleep for.
pub const SLEEPS: [Duration; 2] = [Duration::from_millis(1), Duration::from_millis(2)];

/// How long a free proc's wait for a packet, room or an answer lasts
/// before its own wake readies it: every wait ends, so a free proc never
/// waits for good, and a world of free procs has no deadlock of its own.
pub const WAIT: Duration = Duration::from_millis(2);

/// The room in the node a free proc spawns its children into, when it
/// spawns them into a node.
pub const ROOM: usize = 10;

/// The charges a free proc may make: in a node of [`ROOM`] bytes, two of
/// the larger do not fit at once, and the smaller fits beside either.
pub const CHARGES: [usize; 2] = [1, 8];

/// What a free proc does in one step: one primitive of the core.
///
/// A step that made progress goes again. A step that found something to
/// wait for waits for it, with a wake [`WAIT`] out. A step that did
/// neither, such as a read of a closed link, sleeps for the shortest of
/// [`SLEEPS`], which leaves the world as [`Action::Sleep`] with that time
/// does. The proc says which itself, as any proc that calls `again` does:
/// what it cannot tell from its own calls, whether an end it closes was
/// open and whether a packet it sent was queued or dropped, the lab reads
/// from the core before the step and leaves in the world's state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum Action {
    /// Sleeps: a wake this long from now.
    Sleep(Duration),
    /// Reads a packet from its end of the link it holds.
    Recv,
    /// Sends a packet from its end of the link it holds.
    Send,
    /// Closes its end of the link it holds.
    Close,
    /// Reads a packet from its inbox, which its children post to.
    RecvMail,
    /// Closes its inbox.
    CloseMail,
    /// Posts a packet to its parent's inbox.
    Post,
    /// Charges this many bytes to its node.
    Charge(usize),
    /// Gives back the charge it holds.
    Release,
    /// Spawns a child, into the node it spawns into or into its own.
    Spawn {
        /// Into the node of [`ROOM`] bytes that its children share.
        in_node: bool,
    },
    /// Spawns a child into the node its children share, with an inbox the
    /// child reads, made in that node and handed to the child in the same
    /// step: what waits in it counts against the node from then on.
    SpawnReading,
    /// Spawns a proc under no proc, which outlives it.
    SpawnFree,
    /// Asks the outside.
    Ask,
    /// Looks for the answer to its ask.
    Await,
    /// Ends, which cancels its children.
    Done,
    /// Reads a packet from its end of the link it holds with the packet's
    /// charge (`Env::recv_paid`): it then holds that charge, folded into
    /// the one it held if it held one (`Env::absorb`). Only in the world
    /// the core's mutations run in, where the lab checks that a packet
    /// goes only with its charge and that a fold keeps the bytes of both.
    RecvPaid,
    /// Waits for the other end of the link it holds to take a packet it
    /// sent, if one waits there. Only in the world the core's mutations run
    /// in, where the lab keeps each proc's own account of what it waits for.
    WaitTaken,
    /// Gives the charge it holds back twice: a misstep, which the world
    /// ends the proc for. Only in the world the core's mutations run in.
    ReleaseTwice,
}

/// A proc whose steps the explorer chooses, while the world's allowance
/// of steps lasts.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Free {
    /// Its end of a link, if it holds one.
    end: Option<LinkEnd>,
    /// Its inbox's read and post ends, once it has spawned a child.
    inbox: Option<(LinkEnd, LinkEnd)>,
    /// Its parent's inbox's post end, if it was spawned by a free proc.
    post: Option<LinkEnd>,
    /// The node it spawns children into, once it has made it.
    node: Option<BudgetId>,
    /// The charge it holds.
    held: Option<Charge>,
    /// Its ask whose answer it has not taken.
    ask: Option<AskId>,
    /// The end it found empty in its last step, and waits for a packet at,
    /// by its own account.
    reading: Option<LinkEnd>,
    /// The end it waits at for a take, by its own account, and how many
    /// of its packets waited at the other end when it began to wait.
    taking: Option<(LinkEnd, usize)>,
}

impl Free {
    /// A free proc that holds `end`, if any.
    pub fn new(end: Option<LinkEnd>) -> Free {
        Free {
            end,
            inbox: None,
            post: None,
            node: None,
            held: None,
            ask: None,
            reading: None,
            taking: None,
        }
    }

    /// The end it waits for a packet at, by its own account: one it found
    /// empty in its last step.
    pub fn reading(&self) -> Option<LinkEnd> {
        self.reading
    }

    /// The end it waits at for a take, by its own account, and how many of
    /// its packets waited at the other end when it began to wait.
    pub fn taking(&self) -> Option<(LinkEnd, usize)> {
        self.taking
    }

    /// The end `action` reads from with the packet's charge, if it does.
    pub fn reads_paid(&self, action: Action) -> Option<LinkEnd> {
        match action {
            Action::RecvPaid => self.end,
            _ => None,
        }
    }

    /// The bytes of the charge it holds, if it holds one.
    pub fn held(&self) -> usize {
        self.held.as_ref().map_or(0, Charge::bytes)
    }

    /// The end `action` closes, if it closes one.
    pub fn closes(&self, action: Action) -> Option<LinkEnd> {
        match action {
            Action::Close => self.end,
            Action::CloseMail => self.inbox.map(|(read, _)| read),
            _ => None,
        }
    }

    /// The end `action` sends from, if it sends.
    pub fn sends_from(&self, action: Action) -> Option<LinkEnd> {
        match action {
            Action::Send => self.end,
            Action::Post => self.post,
            _ => None,
        }
    }

    /// Sends a packet from `end`, and says in the world's state that it
    /// went if the core says so, for the lab to take at once.
    fn send(&mut self, end: LinkEnd, env: &mut Env<'_, Seen, Part>) -> Waits {
        let went = env.send(end, Packet::new([0])).is_ok();
        if went {
            env.state().sent = Some(end);
        }
        Waits::from(!went)
    }

    /// Reads `end`, noting it as the end it waits at if it finds nothing.
    fn recv(&mut self, end: LinkEnd, env: &mut Env<'_, Seen, Part>) -> Waits {
        match env.recv(end) {
            Ok(Some(_)) => Waits::Not,
            Ok(None) => {
                if env.state().accounts {
                    self.reading = Some(end);
                }
                Waits::For
            }
            Err(_) => Waits::Idle,
        }
    }

    /// Every action this proc may take in its next step, given what the
    /// world's state says is left of the steps and the spawns. With no
    /// step left, it may only end.
    pub fn choices(&self, seen: &Seen, out: &mut Vec<Action>) {
        out.push(Action::Done);
        if seen.steps_left == 0 {
            return;
        }
        out.extend(SLEEPS.map(Action::Sleep));
        if self.end.is_some() {
            out.extend([Action::Recv, Action::Send, Action::Close]);
            if seen.accounts {
                out.push(Action::WaitTaken);
                out.push(Action::RecvPaid);
            }
        }
        if self.inbox.is_some() {
            out.extend([Action::RecvMail, Action::CloseMail]);
        }
        if self.post.is_some() {
            out.push(Action::Post);
        }
        match self.held {
            Some(_) if seen.accounts => out.extend([Action::Release, Action::ReleaseTwice]),
            Some(_) => out.push(Action::Release),
            None => out.extend(CHARGES.map(Action::Charge)),
        }
        if seen.spawns_left > 0 {
            out.extend([
                Action::Spawn { in_node: false },
                Action::Spawn { in_node: true },
                Action::SpawnFree,
            ]);
            if seen.spawn_reading {
                out.push(Action::SpawnReading);
            }
        }
        out.push(match self.ask {
            Some(_) => Action::Await,
            None => Action::Ask,
        });
    }

    /// Does `action`, and says whether it found something to wait for.
    fn act(&mut self, action: Action, env: &mut Env<'_, Seen, Part>) -> Waits {
        match action {
            Action::Sleep(duration) => {
                env.wake_at(env.now() + duration)
                    .expect("a sleep is later than now");
                return Waits::Woken;
            }
            Action::Recv => return self.recv(self.end(), env),
            Action::RecvPaid => match env.recv_paid(self.end()) {
                Ok(Some((_, charge))) => match &mut self.held {
                    Some(held) => {
                        let folded = env.absorb(held, charge);
                        assert!(folded.is_ok(), "two charges on its own node fold");
                    }
                    None => self.held = Some(charge),
                },
                Ok(None) => return Waits::For,
                Err(_) => return Waits::Idle,
            },
            Action::Send => return self.send(self.end(), env),
            Action::Close => env.close(self.end()),
            Action::WaitTaken => {
                let end = self.end();
                let sent = env.waiting(end.other());
                if sent == 0 {
                    // Nothing it sent waits there: nothing to wait for.
                    return Waits::Idle;
                }
                env.wait_taken(end);
                self.taking = Some((end, sent));
                return Waits::For;
            }
            Action::RecvMail => {
                let (read, _) = self.inbox.expect("a proc reads only an inbox it made");
                return self.recv(read, env);
            }
            Action::CloseMail => {
                let (read, _) = self.inbox.expect("a proc closes only an inbox it made");
                env.close(read);
            }
            Action::Post => {
                let post = self.post.expect("a proc posts only to its parent's inbox");
                return self.send(post, env);
            }
            Action::Charge(bytes) => {
                self.held = env.charge(bytes);
                // Refused, by its own account, which the lab takes at once.
                env.state().refused = self.held.is_none();
                return Waits::from(self.held.is_none());
            }
            Action::Release => env.release(self.held.take().expect("a proc gives back a charge")),
            Action::ReleaseTwice => {
                let held = self.held.take().expect("a proc gives back a charge");
                let again = held.fork();
                env.release(held);
                env.release(again);
            }
            Action::Spawn { in_node } => {
                env.state().spawns_left -= 1;
                let mut child = Free::new(None);
                let (_, post) = *self
                    .inbox
                    .get_or_insert_with(|| env.inbox(Some(one_packet())));
                child.post = Some(post);
                if in_node {
                    let node = *self.node.get_or_insert_with(|| env.child_budget(ROOM));
                    env.spawn_in(node, Part::Free(child));
                } else {
                    env.spawn(Part::Free(child));
                }
            }
            Action::SpawnReading => {
                env.state().spawns_left -= 1;
                let node = *self.node.get_or_insert_with(|| env.child_budget(ROOM));
                let (read, post) = env.inbox_in(node, Some(one_packet()));
                let mut child = Free::new(None);
                child.inbox = Some((read, post));
                let id = env.spawn_in(node, Part::Free(child));
                env.give(read, id);
            }
            Action::SpawnFree => {
                env.state().spawns_left -= 1;
                let mut child = Free::new(None);
                let (_, post) = *self
                    .inbox
                    .get_or_insert_with(|| env.inbox(Some(one_packet())));
                child.post = Some(post);
                env.spawn_free(Part::Free(child));
            }
            Action::Ask => self.ask = Some(env.ask()),
            Action::Await => {
                let id = self.ask.expect("a proc waits only for its own ask");
                if !env.answered(id) {
                    return Waits::For;
                }
                self.ask = None;
            }
            Action::Done => unreachable!("a proc that is done takes no step"),
        }
        Waits::Not
    }

    /// Its end of the link it holds.
    fn end(&self) -> LinkEnd {
        self.end.expect("a proc uses only a link it holds")
    }
}

/// What a step found to wait for.
enum Waits {
    /// Nothing, and it made progress.
    Not,
    /// Nothing, and it did nothing.
    Idle,
    /// A packet, room or an answer, which the core now waits for with it.
    For,
    /// Its own wake.
    Woken,
}

impl From<bool> for Waits {
    fn from(waits: bool) -> Waits {
        if waits { Waits::For } else { Waits::Not }
    }
}

impl Step<Seen, Part> for Free {
    type Output = ();

    /// Takes the action the explorer chose, which it finds in the
    /// world's state.
    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        let action = env
            .state()
            .action
            .take()
            .expect("the explorer chose this step's action");
        // What it waited for before, it no longer waits for once stepped.
        self.reading = None;
        self.taking = None;
        if action == Action::Done {
            return Poll::Ready(());
        }
        env.state().steps_left -= 1;
        let unchanged = std::mem::take(&mut env.state().unchanged);
        let now = env.now();
        match self.act(action, env) {
            Waits::Woken => {}
            Waits::For => env.wake_at(now + WAIT).expect("a wait ends later than now"),
            Waits::Not if !unchanged => env.again(),
            Waits::Not | Waits::Idle => env
                .wake_at(now + SLEEPS[0])
                .expect("a sleep is later than now"),
        }
        Poll::Pending
    }
}

impl Rebase for Free {
    fn rebase(&mut self, basis: &mut Basis) {
        self.end.rebase(basis);
        self.inbox.rebase(basis);
        self.post.rebase(basis);
        self.node.rebase(basis);
        self.held.rebase(basis);
        self.ask.rebase(basis);
        self.reading.rebase(basis);
        if let Some((end, _)) = &mut self.taking {
            end.rebase(basis);
        }
    }
}

/// An action names no id and no time.
impl Rebase for Action {
    fn rebase(&mut self, _: &mut Basis) {}
}
