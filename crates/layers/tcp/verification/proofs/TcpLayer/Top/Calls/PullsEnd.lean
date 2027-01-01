import LayerTcpAcceptance.SettledGone
import TcpLayer.Lemmas.Close.ReportDrain
import TcpLayer.Top.Calls.Relation

/-! # The reports of a host come to an end

`pulls_end`: on every reached host each pull answers, and after finitely many that answer a report one answers that
there is none. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
  {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- The pulls at `now`, one after the other, each answer a report until one answers that there is none. -/
inductive PullsEnd (mem : memory.Memory M Bf Rn Rw Ow) (now : U64) : Tcp M Bf Rn Rw Ow → Prop
  | last {s next} (read : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem s now = ok (.Nothing, next)) : PullsEnd mem now s
  | more {s next notice} (read : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem s now = ok (.Up notice, next)) (rest : PullsEnd mem now next) : PullsEnd mem now s

private theorem pulls_end_of_count (laws : TcpStorageLaws mem) (now : U64) {n : Usize} {s : Tcp M Bf Rn Rw Ow}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) : PullsEnd mem now s := by
  induction rank : TcpLayerTopClosePull.pendingReportCount mem s.rows using Nat.strong_induction_on generalizing s with
  | _ _ ih =>
    obtain ⟨_, _, read, after, ⟨rfl, -⟩ | ⟨_, rfl, fewer⟩⟩ :=
      TcpLayerTopClosePull.takes_pull_report_progress mem laws.rows s now counted
    · exact .last read
    · exact .more read (ih _ (rank ▸ fewer) after rfl)

/-- The pulls of a reached host end. -/
theorem pulls_end (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (now : U64) : PullsEnd mem now s :=
  let ⟨_, counted⟩ := TcpLayerAcceptance.counted_of_rel rel
  pulls_end_of_count laws now counted

end TcpTop
