import TcpLayer.Top.Calls.New
import TcpLayer.Lemmas.Start.ResolutionWaiters
import TcpLayer.Top.Join.ListenEmpty

/-! # The host the constructor gives -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpTop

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

end TcpLayerAcceptance
