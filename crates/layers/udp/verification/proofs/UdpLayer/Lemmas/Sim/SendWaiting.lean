import UdpLayer.Top.MatchedLists
import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.QueueRemove
import UdpLayer.Lemmas.QueueWait

/-! # The sends of a queue, its octets moved or a datagram taken out

An entry stands for a send by its addresses, its parts and its octets
(`SendOf.elsewhere`): not by where those lie or which neighbour lookup it waits
for. So the queue left by `remove` holds the other sends
(`TxQueue.removed`), and one whose entries wait for other lookups the same
sends (`TxQueue.rewaited`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpLayerTop

set_option autoImplicit false

namespace UdpLayerSim

/-- The entry `m` with its octets elsewhere, or waiting for another lookup,
stands for the same send. -/
theorem SendOf.elsewhere {c : Cfg} {pay pay' : List U8} {m : Meta} {p : Udp.Host.Taken} {offset : Usize}
    {wait : WaitV6} (h : SendOf c pay m p)
    (octets : octetsOf pay' { m with offset, wait_v6 := wait } = octetsOf pay m) :
    SendOf c pay' { m with offset, wait_v6 := wait } p := by
  obtain ⟨o, ho⟩ := h.outbound
  exact { h with
    outbound := ⟨o, { ho with source := ho.source.congr rfl rfl }⟩
    data := by rw [octets]; exact h.data }

/-- An entry that stands for the same datagram stands for the same send. -/
theorem SendOf.waiting {c : Cfg} {pay pay' : List U8} {m m' : Meta} {p : Udp.Host.Taken}
    (same_ : waitingOf pay' m' = waitingOf pay m) (h : SendOf c pay m p) : SendOf c pay' m' p := by
  simp only [waitingOf, Waiting.mk.injEq] at same_
  obtain ⟨from_, to_, port, len, entry, wait, octets⟩ := same_
  obtain ⟨_, _, _, _, _, _, _⟩ := m
  obtain ⟨_, _, _, _, _, _, _⟩ := m'
  dsimp only at from_ to_ port len entry wait
  subst from_ to_ port len entry wait
  exact h.elsewhere octets

/-- It may go as before, too. -/
theorem FixedSend.waiting {c : Cfg} {pay pay' : List U8} {m m' : Meta} {p : Udp.Host.Taken}
    (same_ : waitingOf pay' m' = waitingOf pay m) (h : FixedSend c m p) : FixedSend c m' p := by
  simp only [waitingOf, Waiting.mk.injEq] at same_
  obtain ⟨from_, to_, port, len, entry, wait, _⟩ := same_
  obtain ⟨_, _, _, _, _, _, _⟩ := m
  obtain ⟨_, _, _, _, _, _, _⟩ := m'
  dsimp only at from_ to_ port len entry wait
  subst from_ to_ port len entry wait
  exact { h with }

/-- The queue `remove` leaves holds the other sends. -/
theorem TxQueue.removed {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} {c : Cfg} {tx tx' : Queue M P} {g : List Udp.Host.Taken}
    {es es' : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {before : Usize}
    (h : TxQueue refM refP c tx g es met pay)
    (out : RemoveOut refM mutM refP mutP tx es met pay before tx' es' met' pay') :
    TxQueue refM refP c tx' (g.eraseIdx before.val) es' met' pay' := {
  view := out.view
  sends := older_forall₂ (es := es.eraseIdx before.val) SendOf.waiting
    (by rw [out.others, List.eraseIdx_map]) (forall₂_eraseIdx h.sends _)
  fixed := older_forall₂ (es := es.eraseIdx before.val) FixedSend.waiting
    (by rw [out.others, List.eraseIdx_map]) (forall₂_eraseIdx h.fixed _)
  packed := out.size ▸ out.packed h.packed }

/-- Entries that wait for other lookups, the octets where they were, stand for
the same sends. -/
theorem TxQueue.rewaited {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {c : Cfg} {tx tx' : Queue M P} {g : List Udp.Host.Taken} {es es' : List Meta} {met met' : Slice Meta} {pay : Slice U8}
    (h : TxQueue refM refP c tx g es met pay) (v : View refM refP tx' es' met' pay)
    (others : List.Forall₂ (fun m' m => ∃ wait, m' = waitingFor wait m) es' es) : TxQueue refM refP c tx' g es' met' pay := by
  have places := others.length_eq
  refine { view := v
           sends := List.forall₂_iff_get.2 ⟨places.trans h.sends.length_eq, fun k inside there => ?_⟩
           fixed := List.forall₂_iff_get.2 ⟨places.trans h.fixed.length_eq, fun k inside there => ?_⟩
           packed := (runs_same (others.imp fun _ _ ⟨_, is⟩ => is ▸ rfl)).symm ▸ h.packed } <;>
    obtain ⟨wait, is⟩ := others.get inside (places ▸ inside) <;> rw [is]
  · exact (h.sends.get _ there).elsewhere rfl
  · exact { h.fixed.get (places ▸ inside) there with }

end UdpLayerSim
