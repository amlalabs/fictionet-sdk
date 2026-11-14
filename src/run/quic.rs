//! The async run's placement of generic QUIC connection procs.

use super::{AsyncState, JobRegion, RegionWork, RunOwn, RunPickStep, RunProc, RunWake, RunWork};
use crate::stdlib::layer::{Audit, Layer, Top};
use crate::stdlib::services::quic::{ConnectionProc, Quic, QuicWorld};
use crate::world::{BudgetId, Env, ProcId};

impl<A> QuicWorld<RunProc, A, RunWake> for AsyncState
where
    A: Layer<Lower = Quic, Upper = Top> + Audit + Send + 'static,
    A::Report: Audit + Send + 'static,
    A::Work: RunWork<Output = A::Done>,
    A::Done: Send + 'static,
{
    fn open_quic(
        env: &mut Env<'_, Self, RunProc>,
        node: BudgetId,
        connection: ConnectionProc<A, RunWake>,
    ) -> ProcId {
        let parent = JobRegion::current(env.state()).expect("the QUIC listener runs in a region");
        let connection = RegionWork::new(parent, connection);
        env.spawn_in(node, RunOwn::Work(RunPickStep::new(connection)))
    }
}
