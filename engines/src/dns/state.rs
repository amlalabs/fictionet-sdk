use fictionet_core::Time;

/// A canonical, uncompressed wire name. ASCII case is folded on input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    pub(super) bytes: [u8; 255],
    pub(super) len: usize,
}

/// An Internet host address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    V4([u8; 4]),
    V6([u8; 16]),
}

/// The address and UDP port at one end of a DNS exchange.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Endpoint {
    pub address: Address,
    pub port: u16,
}

/// A single Internet address lookup. The world supplies the ID and ports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Query {
    pub id: u16,
    pub name: Name,
    pub kind: u16,
    pub local: Endpoint,
    pub server: Endpoint,
    pub deadline: Time,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Name,
    Message,
    Unsupported,
    Timeout,
    Response(u8),
    NoAddress,
}

/// A terminal result, retaining the query it belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Resolution {
    pub query: Query,
    pub result: Result<Address, Failure>,
}

#[derive(Clone, Copy)]
pub(super) struct Reply {
    pub id: u16,
    pub name: Name,
    pub kind: u16,
    pub source: Endpoint,
    pub destination: Endpoint,
    pub result: Result<Address, Failure>,
}

#[derive(Clone, Copy)]
pub(super) enum State {
    Idle,
    Waiting(Query),
    Complete(Resolution),
}

impl Query {
    pub(super) fn matches(self, reply: Reply) -> bool {
        self.id == reply.id
            && self.name == reply.name
            && self.kind == reply.kind
            && self.server == reply.source
            && self.local == reply.destination
    }
}

impl State {
    pub fn receive(self, now: Time, reply: Reply) -> Self {
        match self {
            Self::Waiting(query) => {
                if now.0 >= query.deadline.0 {
                    Self::Complete(Resolution {
                        query,
                        result: Err(Failure::Timeout),
                    })
                } else if query.matches(reply) {
                    Self::Complete(Resolution {
                        query,
                        result: reply.result,
                    })
                } else {
                    self
                }
            }
            _ => self,
        }
    }

    pub fn expire(self, now: Time) -> Self {
        match self {
            Self::Waiting(query) if now.0 >= query.deadline.0 => Self::Complete(Resolution {
                query,
                result: Err(Failure::Timeout),
            }),
            _ => self,
        }
    }
}

/// An application answer. A missing address refuses the question.
pub enum AuthorityCommand {
    Answer {
        question: u64,
        address: Option<Address>,
        ttl: u32,
    },
}

/// A question retained until answered or expired.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthorityEvent {
    Question { question: u64, query: Query },
}

/// The single lookup command.
pub enum ResolverCommand {
    Query(Query),
}

/// The terminal lookup event.
pub enum ResolverEvent {
    Resolution(Resolution),
}

impl Address {
    pub const fn kind(self) -> u16 {
        match self {
            Self::V4(_) => 1,
            Self::V6(_) => 28,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Slot {
    Empty,
    Question {
        question: u64,
        query: Query,
        recursion: bool,
        announced: bool,
    },
    Answer {
        query: Query,
        recursion: bool,
        address: Option<Address>,
        ttl: u32,
    },
}

impl Slot {
    pub fn expire(self, now: Time) -> Self {
        match self {
            Self::Question { query, .. } | Self::Answer { query, .. }
                if now.0 >= query.deadline.0 =>
            {
                Self::Empty
            }
            _ => self,
        }
    }

    pub fn deadline(self) -> Option<Time> {
        match self {
            Self::Empty => None,
            Self::Question { query, .. } | Self::Answer { query, .. } => Some(query.deadline),
        }
    }

    pub fn announce(self) -> (Self, Option<AuthorityEvent>) {
        match self {
            Self::Question {
                question,
                query,
                recursion,
                announced: false,
            } => (
                Self::Question {
                    question,
                    query,
                    recursion,
                    announced: true,
                },
                Some(AuthorityEvent::Question { question, query }),
            ),
            _ => (self, None),
        }
    }

    pub fn answer(self, name: u64, address: Option<Address>, ttl: u32) -> Self {
        match self {
            Self::Question {
                question,
                query,
                recursion,
                announced: true,
            } if question == name => {
                if let Some(address) = address
                    && address.kind() != query.kind
                {
                    return self;
                }
                Self::Answer {
                    query,
                    recursion,
                    address,
                    ttl,
                }
            }
            _ => self,
        }
    }
}
