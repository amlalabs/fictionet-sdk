import TcpLayer.Lemmas.Start.ResolutionWaiters
import TcpLayer.Lemmas.Start.RowPlaces
import TcpLayer.Top.Calls.New
import TcpLayer.Top.Calls.NewCount
import TcpLayer.Top.Join.ListenEmpty

/-! # The host the constructor gives -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {c : TcpInit M Bf Rn Rw Ow}
  {start : Tcp M Bf Rn Rw Ow}

/-- A started host is one `Tcp::new` gave: the cookie key and the device's MTU change neither its rows nor
its lesson. -/
theorem startTcp_new (made : startTcp mem c = ok (some start)) :
    ∃ host, Tcp.new mem c.config c.arenas c.key = ok (some host) ∧ start.rows = host.rows ∧
      start.too_big = host.too_big := by
  unfold startTcp at made
  obtain ⟨made₀, new, made⟩ := Library.bind_ok_inv made
  cases made₀ with
  | none => cases Library.ok_inj made
  | some host =>
    dsimp only at made
    obtain ⟨keyed, install, made⟩ := Library.bind_ok_inv made
    obtain ⟨placed, device, made⟩ := Library.bind_ok_inv made
    obtain rfl := Option.some.inj (Library.ok_inj made)
    rw [TcpEffect.Tcp.set_device_mtu_eq] at device
    obtain rfl := Library.ok_inj device
    refine ⟨host, new, ?_⟩
    cases chosen : c.cookieKey with
    | none =>
      rw [chosen] at install
      obtain rfl := Library.ok_inj install
      exact ⟨rfl, rfl⟩
    | some k =>
      rw [chosen] at install
      dsimp only at install
      rw [TcpEffect.set_cookie_key_eq] at install
      obtain rfl := Library.ok_inj install
      exact ⟨rfl, rfl⟩

/-- Every row of a started host is CLOSED. -/
theorem startTcp_listens (laws : TcpStorageLaws mem) (made : startTcp mem c = ok (some start)) :
    ListensEmpty mem start := fun i row slot listening => by
  obtain ⟨host, new, rows, -⟩ := startTcp_new made
  obtain ⟨_, _, _, present⟩ := slot
  rw [rows] at present
  obtain ⟨original, _, reset⟩ := TcpLayerTop.new_rows laws.rows new present
  exact nomatch (TcpLayerTopStart.reset_closed_in_place_spec _ _ _ _ original row reset).1.symm.trans listening

/-- A new host has a row where the caller gave one. -/
theorem startTcp_row (laws : TcpStorageLaws mem) (made : startTcp mem c = ok (some start)) {slot : Usize}
    {original : conn.Conn Bf Rn}
    (present : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row c.arenas.rows slot = ok (some original)) :
    ∃ row, SlotSome mem start slot row := by
  obtain ⟨host, new, rows, -⟩ := startTcp_new made
  obtain ⟨n, count, kept, -⟩ := new_rows_count_kept laws.rows new
  have inside : slot.val < n.val := Nat.lt_of_not_le fun outside =>
    nomatch Library.ok_inj ((laws.rows.2.2.1 _ n slot count outside).symm.trans present)
  obtain ⟨row, read⟩ := tcp_new_rows_populated laws.rows new kept slot inside
  exact ⟨row, n, rows ▸ kept, inside, rows ▸ read⟩

/-- A place without a row was given no memory. -/
theorem startTcp_vacant (laws : TcpStorageLaws mem) (made : startTcp mem c = ok (some start)) {at_ : Usize}
    (empty : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row start.rows at_ = ok none) :
    ¬ ((c.host mem).places (tcpNameId ⟨at_, 0#u64⟩)).HasMemory := by
  change ¬ (rowPlaces mem c.arenas.rows (nameRow (tcpNameId ⟨at_, 0#u64⟩))).HasMemory
  rw [tcpNameId_row, rowPlaces, dite_eq_right fun ⟨_, i, original, same, found, _⟩ => by
    obtain rfl := UScalar.eq_of_val_eq same
    obtain ⟨_, _, _, _, seat⟩ := startTcp_row laws made found
    exact nomatch Library.ok_inj (empty.symm.trans seat)]
  simp [RowPlaces.HasMemory]

end TcpLayerAcceptance
