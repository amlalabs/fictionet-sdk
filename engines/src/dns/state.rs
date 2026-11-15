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
