import RfcFormTcpHeldSettings
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.Calls.ActiveLog
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.PutOffOnly
import TcpLayer.Top.Calls.SameRowEnds
import TcpLayer.Top.Calls.TimedOut
import TcpLayer.Top.Wake.PutOff

/-! # A connection that is put off, on its record

RFC 9293 3.9.1.9: a segment goes between the ends of its connection, with the Differentiated Services field the
application set last. So what holds of every segment put off at the host's clock holds of the addresses and of the octet
that the record gives a connection, in every reading of it, once the connection is put off. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTop (localAddrOf remoteAddrOf)
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAcceptance TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}

/-- A connection that holds one pair is between its ends. -/
theorem pair_of_tcbs {c : Inc Msg} {pair : Lookup.Pair AddressesRoutes.Address}
    (holds : Uniq.tcbsOf c = [pair]) : c.pair = pair := by
  unfold Uniq.tcbsOf at holds
  grind

private theorem addresses_of_ends (ends : conn.Ends) : (endsToPair ends).localSocket.address = localAddrOf ends.network ∧
    (endsToPair ends).remoteSocket.address = remoteAddrOf ends.network := by
  rcases ends with ⟨_ | _⟩ <;> exact ⟨rfl, rfl⟩

/-- In every reading, the last connection log of the record of a row with a pair holds that pair, and no other. -/
theorem tcbsOf_row (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (paired : HasFourTuple row.state) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} (last : (cs (slotRecordId i row)).getLast? = some c) : Uniq.tcbsOf c = [endsToPair row.ends] := by
  obtain ⟨_, base, -⟩ := rel.2
  obtain ⟨_, own, rows, -⟩ := base.witness
  have named := (active_of_open rows.rows slot fun closed => by rw [closed] at paired; exact paired).choose_spec.1.in_names
  exact (Uniq.recordAt_tcbs (reads.1 _ named) last).symm.trans (congrArg (·.tcbs)
    ((recordAt_same_reading base.toRel own rows.rows reads named).trans
      (recordAt_tcb own rows.rows slot paired)))

/-- If a connection was put off at `s₀` under `all₀` and kept its row endpoints and service octet
into `s₁` where it is still put off, then `Q` holds of the addresses and service octet of its
current connection record at `s₁`. -/
theorem PutOffOnly.connection_after
    {nm : fictionet_interface_streams.tcp.TcpName}
    {deviceMtu₀ deviceMtu₁ : U32} {s₀ s₁ : Tcp M Bf Rn Rw Ow}
    {l₀ l₁ : List TcpSettleEv} {h₀ h₁ : List LayerEvSettle}
    {Q Q₁ : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}
    (all₀ : PutOffOnly mem s₀.clock.val Q s₀)
    (rel₀ : TcpRel mem laws config key cookieKey deviceMtu₀ s₀ l₀ h₀)
    (put₀ : PutOff mem s₀ (tcpNameId nm))
    (same : SameRowEnds mem nm s₀ s₁)
    (all₁ : PutOffOnly mem s₁.clock.val Q₁ s₁)
    (rel₁ : TcpRel mem laws config key cookieKey deviceMtu₁ s₁ l₁ h₁)
    (put₁ : PutOff mem s₁ (tcpNameId nm))
    {cs : Nat → List (Inc Msg)}
    (reads₁ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu₁) key 0 tcpEndpointConfig
      (toHostLog (project l₁)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} {log : List (Ev Msg)}
    (now₁ : current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l₁))).length = some (c, log)) :
    ∃ network tos,
      c.pair.localSocket.address = localAddrOf network ∧
      c.pair.remoteSocket.address = remoteAddrOf network ∧
      tos.val = 4 * (servicesOf (subLog (tcpNameId nm) (toHostLog (project l₁)))).getLast?.getD 0 ∧
      Q none network tos := by
  obtain ⟨at₀, i₀, row₀, slot₀, is₀, -, marked₀⟩ := put₀
  have hNm₀ : (⟨i₀, row₀.generation⟩ : fictionet_interface_streams.tcp.TcpName) = nm := tcpNameId_inj is₀
  have hi₀ : i₀ = nm.row := congrArg (·.row) hNm₀
  subst hi₀
  obtain ⟨at₁, i₁, row₁, slot₁, is₁, open₁, marked₁⟩ := put₁
  have hNm₁ : (⟨i₁, row₁.generation⟩ : fictionet_interface_streams.tcp.TcpName) = nm := tcpNameId_inj is₁
  have hi₁ : i₁ = nm.row := congrArg (·.row) hNm₁
  have hg₁ : row₁.generation = nm.generation := congrArg (·.generation) hNm₁
  subst hi₁
  have called : ∀ x ∈ subLog (slotRecordId nm.row row₁) (toHostLog (project l₁)), ∀ t call,
      x.ev ≠ .rebuilt (.user t call) := by
    intro x there t call is
    obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp (Uniq.mem_subLog there)
    rcases reads₁.2.cookieOpensOk.2 i (slotRecordId nm.row row₁) x _ place is with
      ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩, _⟩
  obtain ⟨_, base₀, -⟩ := rel₀.2
  obtain ⟨_, base₁, -⟩ := rel₁.2
  obtain ⟨_, own₁, rows₁, -⟩ := base₁.witness
  obtain ⟨connects₁, -⟩ := all₁.row base₁.toRel at₁ slot₁.choose_spec.2.2 marked₁
  have paired₁ : HasFourTuple row₁.incarnation.state := by
    cases state : row₁.incarnation.state with
    | Closed => exact absurd state open₁
    | Listen => exact absurd state connects₁
    | _ => trivial
  obtain ⟨row₀', slot₀', -, -, endsEq, tosEq⟩ := same row₁ slot₁ hg₁ paired₁
  have sameRow₀ : row₀' = row₀ :=
    Option.some.inj (Library.ok_inj (slot₀'.choose_spec.2.2.symm.trans slot₀.choose_spec.2.2))
  subst sameRow₀
  obtain ⟨-, holds₀⟩ := all₀.row base₀.toRel at₀ slot₀.choose_spec.2.2 marked₀
  obtain ⟨_, active₁, -⟩ := active_of_open rows₁.rows slot₁ open₁
  have named₁ := active₁.in_names
  have table₁ := recordAt_tcb own₁ rows₁.rows slot₁ paired₁
  have pair₁ := pair_of_tcbs (tcbsOf_row rel₁ slot₁ paired₁ reads₁
    (last_now reads₁ named₁ (by rwa [is₁])).1)
  have settings₁ := Uniq.settingsNow_of_held (cfg := tcpEndpointConfig) own₁ named₁
    (base₁.toRel.opened.first _) active₁.latest (.inl (table₁ ▸ List.cons_ne_nil _ _))
  have octet₁ :=
    active₁.matched.settings_sync.2.2.2.2.2.2.2.1.symm.trans (congrArg Settings.diffserv settings₁)
  refine ⟨row₀'.incarnation.ends.network, rowTos row₀', ?_, ?_, ?_, holds₀⟩
  · rw [pair₁, (addresses_of_ends row₁.incarnation.ends).1, endsEq]
  · rw [pair₁, (addresses_of_ends row₁.incarnation.ends).2, endsEq]
  · rw [← tosEq, ← is₁, ← diffservNow_record called, diffservNow, ← octet₁,
      ← TcpLayerTopHandshakeStatusSet.tos_mask_div4]
    unfold rowTos
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero
      (TcpLayerTopHandshakeSynRecvArmRstItem.tos_mask_mod4 _))).symm

/-- What holds of every segment put off at the host's clock holds of a connection that is put off: of its addresses, and
of the Differentiated Services field that its record has set last. -/
theorem PutOffOnly.connection (all : PutOffOnly mem s.clock.val Q s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat} (put : PutOff mem s nm)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log)) :
    ∃ network tos, c.pair.localSocket.address = localAddrOf network ∧ c.pair.remoteSocket.address = remoteAddrOf network ∧
      tos.val = 4 * (servicesOf (subLog nm (toHostLog (project l)))).getLast?.getD 0 ∧
      Q none network tos := by
  obtain ⟨_, i, row, _, rfl, _, _⟩ := id put
  exact PutOffOnly.connection_after (nm := ⟨i, row.generation⟩) all rel put (SameRowEnds.refl s) all rel put reads now

#print axioms PutOffOnly.connection

end TcpTop
