import UdpLayer.Effect.CheckSource
import UdpLayer.Effect.SocketBind
import UdpLayer.Effect.SourceOk
import UdpLayer.Effect.SameFamily
import UdpLayer.Lemmas.QueueSizes
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Sim.HostAddress
import UdpLayer.Lemmas.Sim.NamedSource
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Build.BindRequest
import UdpLayer.Record.Build.ReceivePort

/-! # `Sim` under small changes

A row stands for the same part after a step that keeps the held datagrams and
its handle (`row_congr`); an answer that names no handle leaves what every
handle names (`sim_ups`); the first free row (`first_free`); and the source
checks of a socket's queued sends across a check (`check_source_row`,
`SendOf.sameBut`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))

variable {refM} {refP} in
theorem row_congr
    {c : Cfg} {q q' : Udp.Host.Run} {ups ups' : List Up'}
    {i : Usize} {s : Socket M P} {g : List Udp.Host.Taken}
    (h : Row refM refP c q ups i s g) (hh : q'.host.held = q.host.held)
    (hu : handlePort ups' i = handlePort ups i) : Row refM refP c q' ups' i s g :=
  ⟨by rw [hu]; exact h.handle, by rw [hh]; exact h.rx, h.tx, h.slot⟩

variable {mem} in
/-- An answer that names no handle leaves what every handle names. -/
theorem sim_ups
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups ups' : List Up'} {n : Usize}
    (h : Sim mem c s q ups n) (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    Sim mem c s q ups' n := by
  refine sim_frame h [] [] (by sim_same) (by sim_kept) ?_
  sim_rest

/-- The source check never answers the bootstrap mark. -/
theorem check_not_unspecified (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists)
    (x : fictionet_core.addresses.Address) :
    UdpEffect.checkOf s4 s6 a x ≠ SourceCheck.Unspecified := by
  unfold UdpEffect.checkOf
  split <;> simp

/-- The source check never answers that a permission ended. -/
theorem check_not_revoked (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists)
    (x : fictionet_core.addresses.Address) :
    UdpEffect.checkOf s4 s6 a x ≠ SourceCheck.Revoked := by
  unfold UdpEffect.checkOf
  split <;> simp

/-- A queued entry with only its source check changed stands for the same send. -/
theorem SendOf.sameBut {c : Cfg} (ok_ : CfgOk c) {pay : List U8} {m m' : Meta} {p : Udp.Host.Taken}
    (h : SendOf c pay m p) (same_ : SameBut c.s4 c.s6 c.addrs m m') : SendOf c pay m' p := by
  have entry := same_.entry
  rw [same_.rest]
  generalize m'.entry = e at entry
  rcases entry with rfl | ⟨o, check, again⟩
  · exact h
  obtain ⟨was, out⟩ := h.outbound
  obtain ⟨entry, specified, not_revoked, rfl, checked⟩ := again
  obtain rfl : was = o := by cases was; cases o; cases out.entry.symm.trans entry; rfl
  obtain rfl := checked h.sameFamily
  have now_not_revoked := recheckOf_not_revoked m.local was.check _ (check_not_revoked c.s4 c.s6 c.addrs m.local)
  refine { h with
    outbound := ⟨{ was with check := recheckOf m.local was.check (UdpEffect.checkOf c.s4 c.s6 c.addrs m.local) },
      { out with entry := rfl, source := ?_ }⟩
    ended := h.ended.trans ((revokedEntry_false entry not_revoked).symm.trans (revokedEntry_false rfl now_not_revoked)) }
  cases out.source with
  | named _ _ names _ asked reported =>
    exact .named (recheckOf_not_unspecified _ _ _ (check_not_unspecified _ _ _ _)) now_not_revoked names
      (fun held => host_of_checkOf ok_ names (checked_of_recheckOf held)) asked reported
  | boot boot => exact absurd boot.unspecified specified
  | revoked ended => exact absurd ended.revoked not_revoked
  | unnamed _ zero asked none_ =>
    refine .unnamed ?_ zero asked none_
    rw [recheckOf_zero zero, UdpEffect.checkOf]
    split <;> simp

/-- It may go as before, too: a source that is the host's is now checked. -/
theorem FixedSend.sameBut {c : Cfg} (ok_ : CfgOk c) {m m' : Meta} {p : Udp.Host.Taken}
    (h : FixedSend c m p) (family : same_family m.local m.remote = ok true)
    (same_ : SameBut c.s4 c.s6 c.addrs m m') : FixedSend c m' p := by
  have entry := same_.entry
  rw [same_.rest]
  generalize m'.entry = e at entry
  rcases entry with rfl | ⟨o, check, again⟩
  · exact h
  obtain ⟨entry, specified, not_revoked, rfl, checked⟩ := again
  refine { h with own := .inr ?_ }
  obtain ⟨host, _⟩ := h.own.resolve_left fun marked => by
    rw [entry] at marked
    cases is : o.check <;> simp_all [unspecOf]
  refine ⟨host, .inl ?_⟩
  rw [← checked family, (hostAddress_source ok_ family host).2.1, recheckOf_held]
  rfl

/-- Changing source checks changes no datagram's neighbour lookup. -/
theorem waits_sameBut {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists} {es es' : List Meta}
    (h : List.Forall₂ (UdpQueue.SameBut s4 s6 a) es es') : es'.map Meta.wait_v6 = es.map Meta.wait_v6 := by
  induction h with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons, List.map_cons, ih, one.rest]

/-- What `Socket::check_source` leaves of the socket `s`: `s'`, its port,
addresses, receive queue, waiting datagrams and permission unchanged and its send queue
standing for the same sends `g`. -/
structure CheckSourceOut (c : Cfg) (s s' : Socket M P)
    (g : List Udp.Host.Taken) : Prop where
  /-- The port. -/
  port : s'.port = s.port
  /-- The address. -/
  address : s'.address = s.address
  /-- The remote. -/
  remote : s'.remote = s.remote
  /-- The receive queue. -/
  rx : s'.rx = s.rx
  /-- As many datagrams wait. -/
  waiting : s'.waiting = s.waiting
  /-- The bootstrap permission. -/
  bootstrap : s'.bootstrap = s.bootstrap
  /-- Each datagram's neighbour lookup. -/
  waits : ∀ es met pay, View refM refP s.tx es met pay →
    ∃ es' met' pay', View refM refP s'.tx es' met' pay' ∧ es'.map Meta.wait_v6 = es.map Meta.wait_v6
  /-- The size of the send queue. -/
  sizes : UdpQueue.SameSizes refM refP s.tx s'.tx
  /-- The send queue stands for the same sends. -/
  tx : ∃ es met pay, TxQueue refM refP c s'.tx g es met pay

/-- `Socket::check_source` on a socket whose send queue stands for the sends
`g` leaves one whose send queue stands for them too, its port, addresses
and receive queue unchanged. -/
theorem check_source_row
    (hM : Lawful refM mutM) {c : Cfg} (ok_ : CfgOk c) (s : Socket M P)
    {g : List Udp.Host.Taken}
    (htx : ∃ es met pay, TxQueue refM refP c s.tx g es met pay)
    {AD' : Type} (inst : memory.AddressList AD') (ad : AD') (reads : UdpEffect.ReadsAs inst ad c.addrs)
    (s4 : U32) (s6 : U128) (h4 : s4 = c.s4) (h6 : s6 = c.s6) :
    ∃ s', Socket.check_source refM mutM refP mutP inst s s4 s6 ad = ok s' ∧
      CheckSourceOut refM refP c s s' g := by
  obtain ⟨es, met, pay, ht⟩ := htx
  obtain ⟨s', es', met', hcso⟩ := UdpQueue.check_source_view refM mutM refP mutP inst hM s ht.view s4 s6 ad c.addrs reads
  have hck := hcso.call
  have hp := hcso.port
  have ha := hcso.address
  have hr := hcso.remote
  have hrx := hcso.rx
  have hd := hcso.waiting
  have hb := hcso.bootstrap
  have v' := hcso.view
  have hsb := hcso.rechecked.imp fun _ _ h => h.sameBut
  obtain ⟨_, _, _, checked, rfl⟩ := socket_check_source_writes hck
  subst h4 h6
  have places := hsb.length_eq.symm.trans ht.sends.length_eq
  exact ⟨_, hck,
    { port := hp, address := ha, remote := hr, rx := hrx, waiting := hd, bootstrap := hb,
      sizes := UdpQueue.check_sources_sizes hM _ checked,
      waits := fun _ _ _ v => by
        obtain ⟨rfl, _, _⟩ := view_det v ht.view
        exact ⟨es', met', pay, v', waits_sameBut hsb⟩,
      tx := ⟨es', met', pay, { ht with
        view := v'
        sends := List.forall₂_iff_get.2 ⟨places, fun _ inside there =>
          (ht.sends.get (hsb.length_eq ▸ inside) there).sameBut ok_ (hsb.get _ inside)⟩
        fixed := List.forall₂_iff_get.2 ⟨places, fun _ inside there =>
          (ht.fixed.get (hsb.length_eq ▸ inside) there).sameBut ok_ (ht.sends.get _ there).sameFamily (hsb.get _ inside)⟩
        packed := runs_same (hsb.imp fun _ _ same_ => by rw [same_.rest]; rfl) ▸ ht.packed }⟩ }⟩

end UdpLayerSim
