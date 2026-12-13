import TcpLayer.Lemmas.RowsInvPlus.Prepare.TimerRowEmit
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.NativeRun

/-! # The `TcpTopInvPlus` step of a size refusal that lowers the send MSS

The case `pathLimited … (lost := false)` of `Layer.unsent` on a chosen row:
`limit_segment (Limit::Segment limit)` lowers the row's send MSS, the chosen
segment is cleared and the clock is stepped; nothing is sent. The statement is
the `TooLarge` instance of `TimerRowUnsentPlus` with that native outcome, and
two facts about the selected connection's current log under every reading
the row invariants admit: it does not end in an `.icmp` entry (the case of an
ICMP entry last waits on the `IcmpPathMtuOk` attribution decision), and it has
protocol events or owns its OPEN (`lowersPath_hostReads_eq_any`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey}

/-- A size refusal of the chosen row whose limit lowers its send MSS keeps
`TcpTopInvPlus`, with events at the call. -/
theorem size_refusal_send_lowered_step
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey s' (l ++ es) h)
    (limit : U32) (row w : conn.Conn Bf Rn)
    (hslot : SlotSome mem s' at_ row)
    (hrun : icmp.Conn.limit_segment mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (.Segment limit) 0#u16 0#u16 = ok w)
    (lowered : w.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss)
    (notAfterIcmp : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      RowsInv mem laws config key cookieKey s' cs (l ++ es) →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      ∀ t ie, (entries inc.log).getLast? ≠ some (.icmp t ie))
    (opened : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      RowsInv mem laws config key cookieKey s' cs (l ++ es) →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      inc.proto ≠ [] ∨ ∃ e ∈ inc.own, e.isOpen = true) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ s'' es', m.LayerInst.unsent s' now (.TooLarge limit) = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  intro m r
  obtain ⟨_, _, _, hr_at⟩ := hslot
  obtain ⟨o_mut, back, hread_mut, hmut⟩ := laws.rows.1 s'.rows at_
  rw [hr_at] at hread_mut
  obtain rfl := (TcpLayerScoreboard.ok_inj hread_mut).symm
  have run := unsent_too_large_lowered mem s' now limit at_ row w back selected hmut hrun lowered
  obtain ⟨eff, stepped, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem
    ({ s' with rows := back (some w), prepared := Prepared.Nothing } : Tcp M Bf Rn Rw Ow) now
  -- The invariant step (records, host, trace, Kept, OnTime, queue) is not proved yet.
  sorry

end TcpLayerSizeRefusal
