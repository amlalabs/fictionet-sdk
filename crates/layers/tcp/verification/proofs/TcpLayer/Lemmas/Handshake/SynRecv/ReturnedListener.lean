import TcpLayer.Effect.Output.TickEmpty
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Top.Join.RowsKept

/-! # A listener after its row ran its timers

A half open connection of a listener that is given up returns its row to LISTEN. The row then takes the segment that was for
the connection, and so does a row that was in LISTEN before. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSpecs
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerTopJoin (SlotSome.unique)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvDue

variable {M Bf Rn Rw Ow : Type} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

private def BoundMatches (b : conn.Bound) (net : fictionet_proto_tcp.segment.Network) : Prop :=
  match b, net with
  | .Any, _ => True
  | .V4 a, .V4 _ d => a = d
  | .V6 a, .V6 _ d => a = d
  | _, _ => False

private theorem bound_matches_net_of_local {B E : Type} {row : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {netI : TcpProtoSpec.Network}
    (hbl : ∀ a, boundToAddr row.bound = some a → netI.localAddress = a)
    (hloc : netI.localAddress =
      (match row.ends.network with | .V4 l _ => .v4 l.bv | .V6 l _ => .v6 l.bv))
    (hnetM : match row.ends.network, net with
      | .V4 l r, .V4 s d => l = d ∧ r = s
      | .V6 l r, .V6 s d => l = d ∧ r = s
      | _, _ => False) :
    BoundMatches row.bound net := by
  unfold BoundMatches
  cases hb : row.bound with
  | Any => trivial
  | V4 a =>
    have ha : netI.localAddress = .v4 a.bv := hbl (.v4 a.bv) (by simp [boundToAddr, hb])
    rw [hloc] at ha
    cases hrn : row.ends.network with
    | V4 l r =>
      rw [hrn] at ha hnetM; dsimp only at ha
      injection ha with hbv
      have hl : l = a := (TcpLayerDispatch.bv32_inj l a).mp hbv
      cases net with
      | V4 src dst => exact hl.symm.trans hnetM.1
      | V6 _ _ => exact False.elim hnetM
    | V6 _ _ => rw [hrn] at ha; cases ha
  | V6 a =>
    have ha : netI.localAddress = .v6 a.bv := hbl (.v6 a.bv) (by simp [boundToAddr, hb])
    rw [hloc] at ha
    cases hrn : row.ends.network with
    | V4 _ _ => rw [hrn] at ha; cases ha
    | V6 l r =>
      rw [hrn] at ha hnetM; dsimp only at ha
      injection ha with hbv
      have hl : l = a := (TcpLayerDispatch.bv128_inj l a).mp hbv
      cases net with
      | V4 _ _ => exact False.elim hnetM
      | V6 src dst => exact hl.symm.trans hnetM.1

/-- If an R2 passive return leaves slot `slot` in `LISTEN` (with the same
`local_port` and `bound`), its row takes the segment on `after`: it listens on the
segment's port and binding, and no row holds the segment's connection. (Another
row may listen on the port too; `takeGeneral` keeps the selected slot when the
tick leaves it open.) -/
theorem listenerTakes_after_return_listen
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (readsBefore : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
        (tcpCookieTags cookieKey))
    (rowsBefore : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (frame : TickFrame mem s after slot)
    (oldSlot : SlotSome mem s slot row)
    (oldSr : row.state = .SynReceived) (oldPassive : row.opened = conn.Opened.Passive)
    (newSlot : SlotSome mem after slot current) (newListen : current.state = .Listen)
    (samePort : current.ends.local_port = row.ends.local_port)
    (sameBound : current.bound = row.bound)
    (before : Tcp.find_for mem s net sp dp = ok (some slot)) :
    ListenerTakes mem after current net sp dp := by
  have oldFour : HasFourTuple row.state := by rw [oldSr]; trivial
  have oldSlot' := oldSlot
  obtain ⟨count, countRead, _, _⟩ := oldSlot'
  obtain ⟨res0, hres0, hsome0, _⟩ :=
    find_for_spec laws.rows s count countRead net sp dp
  rw [before] at hres0
  obtain rfl := (Result.ok_injective hres0).symm
  obtain ⟨r0, hs0, hm0⟩ := hsome0 slot rfl
  obtain rfl := (SlotSome.unique hs0 oldSlot).symm
  have hmc0 : MatchesPeerConn row net sp dp := by
    rcases hm0 with hc | hl
    · exact hc
    · rw [hl.1.1] at oldFour; exact False.elim oldFour
  obtain ⟨inc, hlast, hrm, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsBefore oldSlot oldFour
  have hmem : inc ∈ cs (slotRecordId slot row) := List.mem_of_getLast? hlast
  obtain ⟨netI, hnetI, _, htrace⟩ :=
    (readsBefore.1 (slotRecordId slot row) hrm.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hopen := TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace htrace
  have hbl := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hrm oldSr oldPassive
    netI (entries inc.log) (List.Sublist.refl _) hopen
  have hpairEq := hrm.pair_eq oldFour
  have hloc : netI.localAddress =
      (match row.ends.network with | .V4 l _ => .v4 l.bv | .V6 l _ => .v6 l.bv) := by
    rw [← hpairEq] at hnetI
    unfold endsToPair at hnetI
    cases hrn : row.ends.network with
    | V4 l r =>
      rw [hrn] at hnetI; dsimp only [HostForm.network] at hnetI
      injection hnetI with hnetI; subst hnetI; rfl
    | V6 l r =>
      rw [hrn] at hnetI; dsimp only [HostForm.network] at hnetI
      injection hnetI with hnetI; subst hnetI; rfl
  have hbm : BoundMatches current.bound net := by
    rw [sameBound]
    exact bound_matches_net_of_local hbl hloc hmc0.2.2.2
  have hml1 : MatchesPeerListen current net dp :=
    ⟨newListen, by rw [samePort]; exact hmc0.2.1, hbm⟩
  refine ⟨hml1, fun j other hsj hcj => ?_⟩
  by_cases hji : j = slot
  · subst hji
    obtain rfl := SlotSome.unique hsj newSlot
    have four := hcj.1
    rw [newListen] at four
    exact four
  · have hsj_before : SlotSome mem s j other := (frame.slotSome_iff_of_ne hji).mp hsj
    exact rowsBefore.unique_tcb j slot other row hji hsj_before oldSlot hcj.1 oldFour
      (matched_conn_ends_eq hcj hmc0)

/-- A row that is in LISTEN after its timers takes the segment that the row was for before them. -/
theorem listenerTakes_after_tick {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize} {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (frame : TickFrame mem s after slot)
    (oldSlot : SlotSome mem s slot row) (newSlot : SlotSome mem after slot current) (listens : current.state = .Listen)
    (was : row.state = .Listen ∨ row.state = .SynReceived) (passive : current.opened = .Passive)
    (leaves : TcpEffect.TimersLeave row current) (before : Tcp.find_for mem s net sp dp = ok (some slot)) :
    ListenerTakes mem after current net sp dp := by
  have ends : current.ends = row.ends := congrArg (·.1) leaves.rest
  have bound : current.bound = row.bound := congrArg (·.2.1) leaves.rest
  have opened : current.opened = row.opened := congrArg (·.2.2.1) leaves.rest
  rcases was with was | was
  · obtain ⟨⟨-, port, binding⟩, alone⟩ := listenerTakes_of_find_for laws.rows oldSlot was before
    refine ⟨⟨listens, ends ▸ port, bound ▸ binding⟩, fun j other there names => ?_⟩
    by_cases same : j = slot
    · subst same
      obtain rfl := SlotSome.unique there newSlot
      exact absurd names.1 (listens ▸ id)
    · exact alone j other ((frame.slotSome_iff_of_ne same).mp there) names
  · exact listenerTakes_after_return_listen reads rows frame oldSlot was (opened ▸ passive) newSlot listens
      (ends ▸ rfl) bound before

end TcpLayerTopHandshakeSynRecvDue
