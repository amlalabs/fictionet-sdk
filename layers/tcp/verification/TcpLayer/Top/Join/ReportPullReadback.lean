import TcpLayer.Top.Join.ResolutionSettleMeets

/-! Reading the native TCP report pull independently of UDP and the network. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_core
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type}
variable {mem : memory.Memory M Bf Rn Rw Ow}
variable {laws : TcpStorageLaws mem} {config : memory.Config}
variable {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The native pull advances the open TCP relation with the same clock and
the same RFC report events as the layer's pull proof. A report pull reads
no other input and makes no output down. -/
theorem tcp_report_pull_readback
    {s next : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    {now : U64} {report : layer.Pulled Ab}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (read : (tcpTakes mem).pull s now = ok (report, next)) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ es, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next
        (log ++ es) (h ++ pulled report) ∧
      es.flatMap r.below = [] ∧ es.flatMap r.above = [] ∧
      List.Forall₂ tcpReadingWithSettle.up (ups (pulled report : List LayerEvSettle)) (r.madeUp es) ∧
      r.madeDown es = [] ∧ r.At (r.clock log now) es ∧
      OnTime r log es (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨p, s', es, run, after, timed, deadline, _⟩ :=
    (tcp_meets_open_resolution_with_settle (laws := laws)).pull now related
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans read)
  obtain ⟨below, above, up, down⟩ := Kept.step related.1 after.1
  refine ⟨es, after, ?_, ?_, up, ?_, timed, deadline⟩
  · cases p <;> exact below
  · cases p <;> exact above
  · exact List.length_eq_zero_iff.mp (down.length_eq.symm.trans (by cases p <;> rfl))

/-- The settlement API also addresses a report pull to TCP's own row table. -/
abbrev TcpPollCall := Sum TcpSettleCall Unit
abbrev TcpPollAnswer := Sum TcpSettleAnswer (layer.Pulled Ab)

/-- The report operation is the translated TCP pull at the supplied clock. -/
abbrev tcpHostApiWithPollOn (mem : memory.Memory M Bf Rn Rw Ow) (deviceMtu : U32) :
    Api (Tcp M Bf Rn Rw Ow) TcpPollCall TcpPollAnswer :=
  { call := fun s now q =>
      match q with
      | .inl earlier => do
          let (answer, next) ← (tcpHostApiWithSettleOn mem deviceMtu).call s now earlier
          ok (.inl answer, next)
      | .inr () => do
          let (report, next) ← (tcpTakes mem).pull s now
          ok (.inr report, next)
    admits := fun s q =>
      match q with
      | .inl earlier => (tcpHostApiWithSettleOn mem deviceMtu).admits s earlier
      | .inr () => True }

#print axioms tcp_report_pull_readback

end TcpLayerTopJoin
