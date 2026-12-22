import UdpLayer.Lemmas.Sim.BindFrame
import FictionetStack.Groups.sockets_udp_calls_ends_of
import FictionetStack.Groups.sockets_udp_calls_unheld

/-! The address the public UDP send stores: the bound one, the one the caller
gave, or the zero address of the destination's family. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {U P : Type}

private theorem zero_v4_array_is_zero :
    (toAddress (.V4 (Array.repeat 4#usize 0#u8))).zero = true := by
  have hrep : (Array.repeat 4#usize 0#u8).val = [0#u8, 0#u8, 0#u8, 0#u8] := by decide
  simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hrep]

private theorem zero_v6_array_is_zero :
    (toAddress (.V6 (Array.repeat 16#usize 0#u8))).zero = true := by
  have hrep : (Array.repeat 16#usize 0#u8).val = List.replicate 16 0#u8 := by decide
  simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hrep]

/-- Symbolic audit of the public `SocketSet` UDP facade's address-selection
helper (`sockets.udp_calls.ends_of`):
1. When both `to.local = none` and `row.address = none`, `ends_of` stores the
   unspecified zero address of `to.remote.address`'s family (`(toAddress loc).zero = true`)
   rather than freezing a nonzero default host address.
2. When `to.local = some l`, `ends_of` stores `l` explicitly.
3. When `to.local = none` and `row.address = some l`, `ends_of` stores the
   socket's explicitly bound address `l`. -/
theorem udpSockets_ends_of_symbolic_audit
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {size : Usize} {limits : Usize × Usize}
    {loc rem : fictionet_core.addresses.Address} {sc : SourceCheck}
    (hOk : sockets.udp_calls.ends_of refM mutM refP mutP row to_ size limits =
      ok (.Ok (loc, rem, sc))) :
    rem = to_.remote.address ∧
    (to_.local = none → row.address = none → (toAddress loc).zero = true) ∧
    (∀ l, to_.local = some l → loc = l) ∧
    (∀ l, to_.local = none → row.address = some l → loc = l) := by
  rcases limits with ⟨lim4, lim6⟩
  unfold sockets.udp_calls.ends_of at hOk
  split at hOk
  · cases Library.ok_inj hOk
  · cases hRem : to_.remote.address with
    | V4 r =>
      rw [hRem] at hOk
      simp only [lift, bind_ok] at hOk
      split at hOk
      · cases Library.ok_inj hOk
      · change (if size > lim4 then _ else _) = ok (core.result.Result.Ok (loc, rem, sc)) at hOk
        split at hOk
        · cases Library.ok_inj hOk
        · cases hLoc : to_.local with
          | none =>
            rw [hLoc] at hOk
            cases hRowA : row.address with
            | none =>
              rw [hRowA] at hOk
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hOk))
              exact ⟨rfl, (fun _ _ => zero_v4_array_is_zero), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
            | some a =>
              rw [hRowA] at hOk
              cases a with
              | V4 u =>
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hOk))
                exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => (Option.some.inj h))⟩
              | V6 _ => cases Library.ok_inj hOk
          | some a =>
            rw [hLoc] at hOk
            cases a with
            | V4 u =>
              obtain ⟨sc', _, hTail⟩ := Library.bind_ok_inv hOk
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hTail))
              exact ⟨rfl, (fun h _ => by cases h), (fun _ h => (Option.some.inj h)), (fun _ h _ => by cases h)⟩
            | V6 _ => cases Library.ok_inj hOk
    | V6 r =>
      rw [hRem] at hOk
      simp only [lift, bind_ok, uncurry_apply_pair] at hOk
      split at hOk
      · cases Library.ok_inj hOk
      · change (if size > lim6 then _ else _) = ok (core.result.Result.Ok (loc, rem, sc)) at hOk
        split at hOk
        · cases Library.ok_inj hOk
        · cases hLoc : to_.local with
          | none =>
            rw [hLoc] at hOk
            cases hRowA : row.address with
            | none =>
              rw [hRowA] at hOk
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hOk))
              exact ⟨rfl, (fun _ _ => zero_v6_array_is_zero), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
            | some a =>
              rw [hRowA] at hOk
              cases a with
              | V4 _ => cases Library.ok_inj hOk
              | V6 u =>
                obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hOk))
                exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => (Option.some.inj h))⟩
          | some a =>
            rw [hLoc] at hOk
            cases a with
            | V4 _ => cases Library.ok_inj hOk
            | V6 u =>
              obtain ⟨sc', _, hTail⟩ := Library.bind_ok_inv hOk
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hTail))
              exact ⟨rfl, (fun h _ => by cases h), (fun _ h => (Option.some.inj h)), (fun _ h _ => by cases h)⟩

#print axioms udpSockets_ends_of_symbolic_audit

end StackGlue.Poll
