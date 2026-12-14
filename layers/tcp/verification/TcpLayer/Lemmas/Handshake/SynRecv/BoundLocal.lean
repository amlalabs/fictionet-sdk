import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard

/-! # A passive SYN-RECEIVED log's connection is to the address its OPEN named

A passive OPEN that named a local address (`openPassive (some a)`) only
accepts a connection to that address (RFC 9293 §3.9.1.1; `OpenOk` in
`rfc/tcp`). For a passive SYN-RECEIVED row the passive OPEN is in the part of
its log carried back to LISTEN (`listenCarried`) and names the row's bound
(`RowMatchesInc.syn_recv_listen_carried`), so the log's network has the
bound's address as its local address whenever the log meets `OpenOk`.

* `mem_of_lastCall_some`: the call `lastCall` answers from is in the log;
* `entries_listenCarried_sub`: the carried part's entries are the log's;
* `openOk_of_trace`: `EndpointTraceUntimed` contains `OpenOk`;
* `bound_local`: the result.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvBoundLocal

theorem mem_of_lastCall_some {M α : Type} (tr : List (Entry M)) (f : UserCall → Option α) (v : α)
    (h : lastCall tr f = some v) : ∃ t c, Entry.user t c ∈ tr ∧ f c = some v := by
  unfold lastCall at h
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨e, he, hfe⟩ := hmem
  rw [List.mem_reverse] at he
  cases e with
  | user t c => exact ⟨t, c, he, hfe⟩
  | _ => simp at hfe

theorem entries_append {M : Type} (l1 l2 : List (Ev M)) :
    entries (l1 ++ l2) = entries l1 ++ entries l2 := by
  induction l1 with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [entries, ih]

theorem entries_sublist {M : Type} {l1 l2 : List (Ev M)} (h : l1.Sublist l2) :
    (entries l1).Sublist (entries l2) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons e _ ih =>
    cases e <;> simp only [entries] <;> first | exact ih.cons _ | exact ih
  | cons_cons e _ ih =>
    cases e <;> simp only [entries] <;> first | exact ih.cons_cons _ | exact ih

theorem listenCarried_sublist {M : Type} (a : Agreed) (l : List (Ev M)) :
    (listenCarried a l).Sublist l := by
  unfold listenCarried startPrefix
  dsimp only
  generalize (((List.range (l.length + 1)).filter fun n =>
    phase a (proj (entries (l.take n))) == .start).getLast?.getD 0) = k
  have hlen : (l.take k).length = min k l.length := List.length_take
  rw [hlen]
  have hdrop : l.drop (min k l.length) = l.drop k := by
    by_cases hk : k ≤ l.length
    · rw [Nat.min_eq_left hk]
    · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_of_length_le (by omega)]
  rw [hdrop]
  conv_rhs => rw [← List.take_append_drop k l]
  exact (List.Sublist.refl _).append List.filter_sublist

/-- `EndpointTraceUntimed` contains `OpenOk`. -/
theorem openOk_of_trace {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)}
    {reopened : Bool} {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (h : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie) : OpenOk net tr :=
  h.open_ok

/-- A passive SYN-RECEIVED row's log meets `OpenOk` under `net` only if `net`'s
local address is the row's bound, when the bound names one. `tr` is any log
whose entries contain the record's log's (the ended log, for instance). -/
theorem bound_local {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (net : Network) (tr : List (Entry Msg)) (hsub : (entries inc.log).Sublist tr)
    (hopen : OpenOk net tr) :
    ∀ a, boundToAddr row.bound = some a → net.localAddress = a := by
  intro a ha
  have hf := hm.syn_recv_listen_carried hst hop
  dsimp only at hf
  obtain ⟨-, hlis, -, -, -, hall, -⟩ := hf
  have hls := hlis
  unfold listens at hls
  simp only [beq_iff_eq] at hls
  obtain ⟨t, c, hmem, hc⟩ := mem_of_lastCall_some _ _ _ hls
  cases c with
  | openPassive la =>
    have hla : la = boundToAddr row.bound := hall _ hmem
    have hmem' : Entry.user t (UserCall.openPassive la) ∈ tr :=
      ((entries_sublist (listenCarried_sublist inc.agreed inc.log)).trans hsub).subset hmem
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem'
    rw [hla, ha] at hi
    exact ((hopen.1 i t _ hi).1 a (Or.inr rfl)).1
  | _ => simp at hc

end TcpLayerTopHandshakeSynRecvBoundLocal
