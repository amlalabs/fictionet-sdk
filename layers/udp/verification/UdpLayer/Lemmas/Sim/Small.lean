import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Build.BindRequest
import UdpLayer.Record.Build.ReceivePort

/-! # `Sim` under small changes

A row stands for the same part after a step that keeps the held datagrams and
its handle (`row_congr`); an answer that names no handle leaves what every
handle names (`sim_ups`); the first free row (`first_free`); and the source
checks of a socket's queued sends across a check (`check_source_row`,
`forall₂_sendOf_sameBut`). -/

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
    {i : Usize} {s : Socket M P} {g : List (Udp.Host.SendRequest × Option Udp.Host.Address)}
    (h : Row refM refP c q ups i s g) (hh : q'.host.held = q.host.held)
    (hu : handlePort ups' i = handlePort ups i) : Row refM refP c q' ups' i s g :=
  ⟨by rw [hu]; exact h.handle, by rw [hh]; exact h.rx, h.tx⟩

variable {mem} in
/-- An answer that names no handle leaves what every handle names. -/
theorem sim_ups
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups ups' : List Up'} {n : Usize}
    (h : Sim mem c s q ups n) (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    Sim mem c s q ups' n := by
  refine sim_frame h [] [] (by sim_same) (by sim_kept) ?_
  sim_rest

theorem first_free (t : R)
    (n : Usize) (h : ∃ i : Usize, i.val < n.val ∧ Free rowsI t i) :
    ∃ F : Usize, F.val < n.val ∧ Free rowsI t F ∧ ∀ j : Usize, j.val < F.val → ¬ Free rowsI t j := by
  classical
  have hP : ∃ k, ∃ i : Usize, i.val = k ∧ i.val < n.val ∧ Free rowsI t i := by
    obtain ⟨i, hi, hf⟩ := h
    have hif : i.val < n.val ∧ Free rowsI t i := ⟨hi, hf⟩
    exact ⟨i.val, i, rfl, hif⟩
  obtain ⟨F, hFk, hFn, hFf⟩ := Nat.find_spec hP
  refine ⟨F, hFn, hFf, fun j hj hjf => ?_⟩
  have := Nat.find_min hP (m := j.val) (by omega)
  exact this ⟨j, rfl, by omega, hjf⟩

theorem socket_bind_bound
    (s : Socket M P)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (h0 : req.port ≠ 0#u16) :
    Socket.bind refM mutM refP mutP s req =
      ok (.Bound (UdpBuild.receivePort req.port (address := req.address) (remote := req.remote)),
        { s with
          port := req.port
          address := req.address
          checked4 := SourceCheck.Unchecked
          checked6 := SourceCheck.Unchecked
          remote := req.remote
          bootstrap := Bootstrap.Off }) := by
  simp [Socket.bind, Socket.receive_port, h0]

/-- A source among the host's other addresses passes `check`. -/
theorem check_held_of_other (s4 : U32) (s6 : U128) (ad : memory.Addresses)
    (l r : fictionet_core.addresses.Address) (h : OtherAddr ad l r) :
    check s4 s6 ad l = ok SourceCheck.Held ∧ same_family l r = ok true := by
  rcases l with u | u <;> rcases r with y | y <;> simp only [OtherAddr] at h
  · obtain ⟨h0, hm⟩ := h
    obtain ⟨b, hb, hbv⟩ := held4_spec ad.v4 (core.num.U32.from_be_bytes u)
    have hb' : b = true := hbv.2 ⟨h0, hm⟩
    subst hb'
    obtain ⟨g, hg, -⟩ := group4_spec s4
    obtain ⟨g', hg', -⟩ := group4_spec (core.num.U32.from_be_bytes u)
    refine ⟨?_, rfl⟩
    unfold check holds
    simp [lift, h0, hg, hg', hb]
  · obtain ⟨h0, hm⟩ := h
    obtain ⟨b, hb, hbv⟩ := held6_spec ad.v6 (core.num.U128.from_be_bytes u)
    have hb' : b = true := hbv.2 ⟨h0, hm⟩
    subst hb'
    obtain ⟨g, hg, -⟩ := group6_spec s6
    obtain ⟨g', hg', -⟩ := group6_spec (core.num.U128.from_be_bytes u)
    refine ⟨?_, rfl⟩
    unfold check holds
    simp [lift, h0, hg, hg', hb]

/-- `check` never answers the bootstrap mark. -/
theorem check_not_unspecified (s4 : U32) (s6 : U128) (ad : memory.Addresses)
    (a : fictionet_core.addresses.Address) : check s4 s6 ad a ≠ ok SourceCheck.Unspecified := by
  intro h
  rcases a with o | o
  · obtain ⟨b, hb⟩ := holds_total s4 s6 ad (.V4 o)
    obtain ⟨g, hg, -⟩ := group4_spec s4
    unfold check at h
    by_cases h0 : core.num.U32.from_be_bytes o = 0#u32 <;>
      simp only [lift, bind_ok, h0, ↓reduceIte, hb, hg] at h <;> split at h <;> simp at h
  · obtain ⟨b, hb⟩ := holds_total s4 s6 ad (.V6 o)
    obtain ⟨g, hg, -⟩ := group6_spec s6
    unfold check at h
    by_cases h0 : core.num.U128.from_be_bytes o = 0#u128 <;>
      simp only [lift, bind_ok, h0, ↓reduceIte, hb, hg] at h <;> split at h <;> simp at h

/-- A queued entry with only its source check changed stands for the same send. -/
theorem sendOf_sameBut {c : Cfg} {pay : List U8} {m m' : Meta}
    {p : Udp.Host.SendRequest × Option Udp.Host.Address}
    (hm : UdpQueue.SameBut c.s4 c.s6 c.addrs m m')
    (h : SendOf c pay m p) : SendOf c pay m' p := by
  have he := hm.entry
  rw [hm.rest]
  generalize m'.entry = e at he
  obtain ⟨o, ho⟩ := h.outbound
  refine { h with outbound := ?_ }
  rcases he with rfl | ⟨o', sc'', hr⟩
  · exact ⟨o, ho⟩
  · have he1 := hr.outbound
    have hnu := hr.specified
    have hchk := hr.checked
    have hre := hr.rewritten
    cases o'
    dsimp only at he1 hnu hre
    subst hre
    rw [ho.entry] at he1
    cases he1
    refine ⟨{ o with check := sc'' }, { ho with entry := rfl, source := ?_ }⟩
    rcases ho.source with hcs | hb
    · have hres := hcs.resolved
      rcases hcs.held with h5 | ⟨hoth, -⟩
      · refine Or.inl { specified := ?_, resolved := hres, held := Or.inl h5 }
        intro hU
        subst hU
        have hsf : same_family m.local m.remote = ok true := by
          revert h5; unfold source_ok
          rcases m.local with x | x <;> rcases m.remote with y | y <;> simp [same_family]
        have := hchk hsf
        exact absurd this (check_not_unspecified c.s4 c.s6 c.addrs m.local)
      · obtain ⟨hck, hsf⟩ := check_held_of_other c.s4 c.s6 c.addrs m.local m.remote hoth
        have := hchk hsf
        rw [hck, Result.ok.injEq] at this
        exact Or.inl { specified := (by rw [← this]; intro h; cases h), resolved := hres,
                       held := Or.inr ⟨hoth, this.symm⟩ }
    · exact absurd hb.unspecified hnu

theorem forall₂_sendOf_sameBut {c : Cfg} {pay : List U8} :
    ∀ {es es' : List Meta} {g : List (Udp.Host.SendRequest × Option Udp.Host.Address)},
      List.Forall₂ (UdpQueue.SameBut c.s4 c.s6 c.addrs) es es' → List.Forall₂ (SendOf c pay) es g →
      List.Forall₂ (SendOf c pay) es' g
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 h2, .cons h3 h4 =>
    .cons (sendOf_sameBut h1 h3) (forall₂_sendOf_sameBut h2 h4)

/-- What `Socket::check_source` leaves of the socket `s`: `s'`, its port,
addresses, receive queue, deferral and permission unchanged and its send queue
standing for the same sends `g`. -/
structure CheckSourceOut (c : Cfg) (s s' : Socket M P)
    (g : List (Udp.Host.SendRequest × Option Udp.Host.Address)) : Prop where
  /-- The port. -/
  port : s'.port = s.port
  /-- The address. -/
  address : s'.address = s.address
  /-- The remote. -/
  remote : s'.remote = s.remote
  /-- The receive queue. -/
  rx : s'.rx = s.rx
  /-- The deferral. -/
  deferred : s'.deferred = s.deferred
  /-- The bootstrap permission. -/
  bootstrap : s'.bootstrap = s.bootstrap
  /-- The send queue stands for the same sends. -/
  tx : ∃ es met pay, TxQueue refM refP c s'.tx g es met pay

/-- `Socket::check_source` on a socket whose send queue stands for the sends
`g` leaves one whose send queue stands for them too, its port, addresses
and receive queue unchanged. -/
theorem check_source_row
    (hM : Lawful refM mutM) {c : Cfg} (s : Socket M P)
    {g : List (Udp.Host.SendRequest × Option Udp.Host.Address)}
    (htx : ∃ es met pay, TxQueue refM refP c s.tx g es met pay)
    (s4 : U32) (s6 : U128) (h4 : s4 = c.s4) (h6 : s6 = c.s6) :
    ∃ s', Socket.check_source refM mutM refP mutP s s4 s6 c.addrs = ok s' ∧
      CheckSourceOut refM refP c s s' g := by
  obtain ⟨es, met, pay, ht⟩ := htx
  obtain ⟨s', es', met', hcso⟩ := UdpQueue.check_source_view refM mutM refP mutP hM s ht.view s4 s6 c.addrs
  have hck := hcso.call
  have hp := hcso.port
  have ha := hcso.address
  have hr := hcso.remote
  have hrx := hcso.rx
  have hd := hcso.deferred
  have hb := hcso.bootstrap
  have v' := hcso.view
  have hsb := hcso.same_but
  subst h4 h6
  exact ⟨s', hck,
    { port := hp, address := ha, remote := hr, rx := hrx, deferred := hd, bootstrap := hb,
      tx := ⟨es', met', pay, { view := v', cap := ht.cap, sends := forall₂_sendOf_sameBut hsb ht.sends }⟩ }⟩


theorem udp_bind_some_ne_zero
    (s : Udp X M P R AD)
    (addr : Option fictionet_core.addresses.Address) (port : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (hrp0 : rp ≠ 0#u16) :
    Udp.bind mem s (UdpBuild.bindRequest port (address := addr) (remote := some (ra, rp))) =
      (match addr with
      | none =>
        if port = 0#u16 then Udp.bind_ephemeral mem s (UdpBuild.bindRequest port (remote := some (ra, rp)))
        else do
          let count ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows
          let (bo, o, t) ← Udp.bind_loop2 mem s.rows s.source4 s.source6 s.addresses port ra rp count
            core.num.Usize.MAX 0#usize
          ok (.Bound bo o, { s with rows := t })
      | some a => do
        let b ← Udp.own mem s a
        if b then
          let b1 ← same_family a ra
          if b1 then
            if port = 0#u16 then Udp.bind_ephemeral mem s (UdpBuild.bindRequest port (address := some a) (remote := some (ra, rp)))
            else do
              let count ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows
              let (bo, o, t) ← Udp.bind_loop3 mem s.rows s.source4 s.source6 s.addresses a port ra rp
                count core.num.Usize.MAX 0#usize
              ok (.Bound bo o, { s with rows := t })
          else
            ok (.Bound (.Refused .FamilyMismatch) none, s)
        else
          ok (.Bound (.Refused .NotLocal) none, s)) := by
  rcases rp with ⟨⟨⟨n, hn⟩⟩⟩
  cases n with
  | zero =>
    exfalso; exact hrp0 (UScalar.eq_of_val_eq rfl)
  | succ k =>
    cases addr <;> (unfold Udp.bind; rfl)

end UdpLayerSim
