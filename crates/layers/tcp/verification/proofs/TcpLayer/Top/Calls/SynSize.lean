import TcpLayer.Lemmas.Emit.Send.H.SizesFill
import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.SynQueued
import TcpProtoSpec.ResetProgress

/-! # The size of an opening segment on a live connection -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {mtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A SYN recorded on a live connection fits in sixty octets, including all TCP options. -/
theorem live_syn_size (rel : TcpRel mem laws config key cookieKey mtu s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes mtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    {x : Tx} (sent : x ∈ txs (proj (entries log))) (syn : x.seg.isSyn = true)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest → syn.wsValues ≠ [] →
      c.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (c.agreed.sndShift = 0 ∧ (ourSyns (proj (entries log))).any (·.wsValues.isEmpty) = true)) :
    x.bytes.length ≤ 60 := by
  obtain ⟨member, rfl⟩ := open_now reads named now_
  have syns : x.seg ∈ ourSyns c.proto :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem sent, syn⟩
  have begun : phase c.agreed c.proto ≠ .start := by
    intro start
    have phase := Uniq.phase_eq_start_iff c.agreed c.proto
    rw [start] at phase
    simp [Uniq.isStartPhase, List.ne_nil_of_mem syns] at phase
  obtain ⟨_, _, inv, _⟩ := rel
  obtain ⟨_, canonical, rows, _⟩ := inv.witness
  obtain ⟨_, _, _, active, _, _, _, same, _⟩ :=
    TcpLayerLate.row_same_events inv.toRel canonical rows.rows reads named member live
      (TcpLayerNothingLeft.holds_tcb live (.inl begun)) first took
  have empty := active.2.2.2.our_syns_ws.2.2.2 _ (same.symm ▸ syns)
  obtain ⟨event, inside, is⟩ := List.mem_filterMap.mp sent
  have event : Event.sent x ∈ c.proto := by cases event <;> cases is; exact inside
  obtain ⟨_, where_⟩ := ResetProgress.withPrefixAux_mem [] _ _ event
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 c member
  have encodes := (trace.events_ok _ where_).sent_ok.1
  have length := (TcpLayerTopEmitSendHSizesFill.encodes_length encodes).1
  rw [empty, List.length_nil, Nat.add_zero, ← header_of_encodes encodes] at length
  change x.bytes.length = 4 * ((x.bytes.getD 12 0).toNat / 16) at length
  have fits := UInt8.toNat_lt (x.bytes.getD 12 0)
  omega

#print axioms live_syn_size

end TcpTop
