import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Close.Spec.HostCloseSpec
import TcpLayer.Inv.TopInv.ActiveOfOpen

/-! # Deadlines across a CLOSE that queues the FIN of a row -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopCloseHelpers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32}

/-- `cs'` is `cs` with the last log of `n` grown, by events of which one is a protocol event: the CLOSE
request at `t`. -/
structure AddsCloseRequest (cs cs' : Nat → List (Inc Msg)) (n t : Nat) : Prop where
  last : ∃ pre inc inc', cs n = pre ++ [inc] ∧ cs' n = pre ++ [inc'] ∧ inc'.agreed = inc.agreed ∧
    inc'.proto = inc.proto ++ [.closeRequested t]
  others : ∀ m, m ≠ n → cs' m = cs m

/-- An event before the CLOSE request that is no protocol event changes nothing of this. -/
theorem AddsCloseRequest.of_quiet {cs mid cs' : Nat → List (Inc Msg)} {n t : Nat} {init : List (Inc Msg)}
    {inc inc₁ : Inc Msg} (adds : AddsCloseRequest mid cs' n t) (old : cs n = init ++ [inc])
    (new : mid n = init ++ [inc₁]) (agreed : inc₁.agreed = inc.agreed) (proto : inc₁.proto = inc.proto)
    (others : ∀ m, m ≠ n → mid m = cs m) : AddsCloseRequest cs cs' n t := by
  obtain ⟨⟨pre, before, after, was, is, same, grown⟩, rest⟩ := adds
  obtain ⟨rfl, one⟩ := List.append_inj' (new.symm.trans was) rfl
  cases one
  exact ⟨⟨init, inc, after, old, is, same.trans agreed, by rw [grown, proto]⟩,
    fun m ne => (rest m ne).trans (others m ne)⟩

/-- A step that changes one open row, keeps it open, and adds only the CLOSE request to the
protocol events of its last log, keeps every deadline. -/
theorem onTime_of_closeRequested {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {cs cs' : Nat → List (Inc Msg)} {t : Nat} {i : Usize} {r r' : conn.Conn Bf Rn}
    (clock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (clock' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ es))
    (queue' : HostQueueInv mem laws s' (l ++ es))
    (reads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey))
    (rows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es))
    (before : s.clock.val ≤ t) (after : s'.clock.val ≤ t)
    (present : SlotSome mem s i r) (open_ : r.state ≠ .Closed)
    (set : TcpLayerTopCloseSpec.RowSet mem s.rows s'.rows i r') (open' : r'.state ≠ .Closed)
    (named : r'.generation = r.generation)
    (adds : AddsCloseRequest cs cs' (slotRecordId i r) t)
    (about : ∀ n ∈ names (toHostLog es), n = slotRecordId i r)
    (noIcmp : ∀ e ∈ es, ∀ t err, e ≠ .unmatchedIcmp t err)
    (sized : ∀ e ∈ es, ∀ (cs : Nat → List (Inc Msg)) (pre : List (HostEv Msg)),
      sizeRefusalOk (tcpNamedConfigOf config.receive_bytes deviceMtu key) cs pre e := by size_ok)
    (quiet : ∀ e ∈ es, e.callQuiet = true := by call_quiet) :
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t := by
  obtain ⟨⟨pre, inc, inc', logs, logs', agreed, proto⟩, others⟩ := adds
  have same : slotRecordId i r' = slotRecordId i r := by unfold slotRecordId; rw [named]
  have present' : SlotSome mem s' i r' := by
    obtain ⟨n, count, below, -⟩ := present
    exact ⟨n, set.1.trans count, below, (set.2 i).trans (ite_eq_left rfl)⟩
  obtain ⟨c, active, -⟩ := active_of_open rows present open_
  obtain ⟨c', active', -⟩ := active_of_open rows' present' open'
  obtain rfl : inc = c := Option.some.inj (by rw [← active.2.2.1, logs, List.getLast?_concat])
  obtain rfl : inc' = c' := Option.some.inj (by rw [← active'.2.2.1, same, logs', List.getLast?_concat])
  refine onTime_of_close_abort_step clock reads rows clock' queue' reads' rows' before after active logs
    logs' others (fun n member => ?_) agreed (fun j r₀ c₀ found => ?_)
    (.inl ⟨⟨_, proto, by simp, by simp [Event.time]⟩, i, r', present', open', same, same ▸ active'.2.2.2⟩)
    noIcmp sized quiet
  · rw [toHostLog_append, TcpLayerTopRecoverable.names_append] at member
    exact (List.mem_append.mp member).elim id fun new => about n new ▸ active.2.2.2.in_names
  by_cases here : j = i
  · subst here
    obtain rfl : r₀ = r' := Option.some.inj
      (Result.ok_injective (found.1.choose_spec.2.2.symm.trans present'.choose_spec.2.2))
    exact .inl ⟨rfl, Option.some.inj (found.2.2.1.symm.trans active'.2.2.1), ⟨_, proto, by simp⟩, same⟩
  · obtain ⟨⟨n, count, below, read⟩, open₀, last, -⟩ := found
    rw [set.2 j, ite_eq_right here] at read
    have other : slotRecordId j r₀ ≠ slotRecordId i r := fun eq =>
      here (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj eq))
    obtain ⟨_, active₀, -⟩ := active_of_open rows ⟨n, set.1.symm.trans count, below, read⟩ open₀
    rw [others _ other, active₀.2.2.1] at last
    cases last
    exact .inr ⟨here, other, active₀⟩

end TcpLayerTopCloseHelpers
