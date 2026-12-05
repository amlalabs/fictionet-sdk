import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Rfc.Find

/-! # Facts about the readings

The maps of `Inv/Sim.lean` are injective where the proofs need it
(`toAddress_inj`, `remoteOf_inj`), and read a socket's bound address and
port family (`bound_to_some`, `port_family_spec`, `overlaps_spec`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

theorem toAddress_octets' (x : fictionet_core.addresses.Address) :
    (toAddress x).octets = addrOcts x := by
  cases x <;> rfl

theorem toAddress_inj {x y : fictionet_core.addresses.Address} (h : toAddress x = toAddress y) :
    x = y := by
  apply addrOcts_inj
  rw [← toAddress_octets', ← toAddress_octets', h]

theorem map_toAddress_inj {x y : Option fictionet_core.addresses.Address}
    (h : x.map toAddress = y.map toAddress) : x = y := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp at h ⊢
  exact toAddress_inj h

theorem remoteOf_inj {x y : Option (fictionet_core.addresses.Address × U16)}
    (h : remoteOf x = remoteOf y) : x = y := by
  rcases x with _ | ⟨a, p⟩ <;> rcases y with _ | ⟨b, r⟩ <;> simp [remoteOf] at h ⊢
  exact ⟨toAddress_inj h.1, UScalar.eq_of_val_eq h.2⟩

theorem bound_to_some (a d : fictionet_core.addresses.Address) :
    ∃ b, bound_to (some a) d = ok b ∧ (b = true ↔ a = d) := by
  obtain ⟨b, hb, hbv⟩ := bound_to_spec (some a) d
  refine ⟨b, hb, ?_⟩
  simp only [localOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or] at hbv
  rw [hbv]
  exact ⟨addrOcts_inj, fun e => by rw [e]⟩

@[simp] theorem toAddress_inj_iff {x y : fictionet_core.addresses.Address} :
    toAddress x = toAddress y ↔ x = y :=
  ⟨toAddress_inj, fun e => by rw [e]⟩

theorem u16_val_inj {x y : U16} : x.val = y.val ↔ x = y :=
  ⟨fun h => UScalar.eq_of_val_eq h, fun e => by rw [e]⟩

open Classical in
theorem bound_to_some_eq (a d : fictionet_core.addresses.Address) :
    bound_to (some a) d = ok (decide (a = d)) := by
  obtain ⟨b, hb, hbv⟩ := bound_to_some a d
  rw [hb]
  cases b
  · have : ¬ a = d := fun e => absurd (hbv.2 e) (by simp)
    simp [this]
  · simp [hbv.1 rfl]

theorem port_family_spec (address : Option fictionet_core.addresses.Address)
    (remote : Option (fictionet_core.addresses.Address × U16)) :
    port_family address remote =
      ok (Udp.Host.ReceivePort.family ⟨address.map toAddress, 0, remoteOf remote⟩) := by
  rcases address with _ | ⟨_⟩ | ⟨_⟩ <;> rcases remote with _ | ⟨⟨_⟩ | ⟨_⟩, _⟩ <;> rfl

/-- `overlaps` is `rfc/udp`'s `ReceivePort.Overlaps`. -/
theorem overlaps_spec (rp : fictionet_interface_datagrams_with_ports.ReceivePort)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ b, overlaps rp req = ok b ∧
      (b = true ↔ (portOfRec rp).Overlaps (bindOf req).receivePort) := by
  rcases rp with ⟨ra, rport, rr⟩
  rcases req with ⟨qa, qport, qr⟩
  let mAddr : Result Bool :=
    match ra with
    | none => ok true
    | some _ => match qa with
      | none => ok true
      | some asked => bound_to ra asked
  let mRem : Result Bool :=
    match rr with
    | none => ok true
    | some p => match qr with
      | none => ok true
      | some p1 => do
          let (mine, mine_port) := p
          let (asked, asked_port) := p1
          let b ← bound_to (some mine) asked
          ok ((mine_port = asked_port) && b)
  let f1 := (portOfRec ⟨ra, rport, rr⟩).family
  let f2 := (bindOf ⟨qa, qport, qr⟩).receivePort.family
  let mFam : Result Bool :=
    match f1 with
    | none => ok true
    | some a => match f2 with
      | none => ok true
      | some b => ok (a = b)
  have haddr : ∃ b1, mAddr = ok b1 ∧
      (b1 = true ↔ ra.map toAddress = none ∨ qa.map toAddress = none ∨
        ra.map toAddress = qa.map toAddress) := by
    dsimp only [mAddr]
    rcases ra with _ | a <;> rcases qa with _ | b <;> simp [bound_to_some_eq]
  have hrem : ∃ b2, mRem = ok b2 ∧
      (b2 = true ↔ remoteOf rr = none ∨ remoteOf qr = none ∨ remoteOf rr = remoteOf qr) := by
    dsimp only [mRem]
    rcases rr with _ | ⟨x, xp⟩ <;> rcases qr with _ | ⟨y, yp⟩ <;>
      simp [bound_to_some_eq, remoteOf, u16_val_inj]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have hf1 : port_family ra rr = ok f1 := port_family_spec ra rr
  have hf2 : port_family qa qr = ok f2 := port_family_spec qa qr
  have hfam : ∃ b3, mFam = ok b3 ∧ (b3 = true ↔ f1 = none ∨ f2 = none ∨ f1 = f2) := by
    dsimp only [mFam]
    cases f1 <;> cases f2 <;> simp
  obtain ⟨b1, hb1, hb1v⟩ := haddr
  obtain ⟨b2, hb2, hb2v⟩ := hrem
  obtain ⟨b3, hb3, hb3v⟩ := hfam
  refine ⟨(((rport = qport) && b1) && b2) && b3, ?_, ?_⟩
  · have hstep : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : Result β},
        x = ok a → f a = y → (x >>= f) = y := fun h1 h2 => by simp [h1, h2]
    unfold overlaps
    dsimp only
    apply hstep (by rcases ra with _ | a <;> rcases qa with _ | b <;> exact hb1)
    apply hstep (by rcases rr with _ | ⟨x, xp⟩ <;> rcases qr with _ | ⟨y, yp⟩ <;> exact hb2)
    apply hstep hf1
    apply hstep hf2
    apply hstep (a := b3) (by
      dsimp only [mFam] at hb3
      cases hf1' : f1 <;> cases hf2' : f2 <;> rw [hf1', hf2'] at hb3 <;> exact hb3)
    rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq, hb1v, hb2v, hb3v, Udp.Host.ReceivePort.Overlaps]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨congrArg UScalar.val h1, h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨UScalar.eq_of_val_eq h1, h2⟩, h3⟩, h4⟩⟩

/-- Every receive port is on a port other than zero. -/
theorem port_ne_zero {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)} {refA : core.convert.AsRef AD memory.Addresses} {BOOT : Result Bootstrap}
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI refA BOOT c s q ups n) {p : Udp.Host.ReceivePort} (hp : p ∈ q.host.ports) :
    p ≠ nullPort := by
  obtain ⟨i, s', -, -, h0, rfl⟩ := (hs.ports p).1 hp
  intro e
  have : s'.port.val = 0 := congrArg Udp.Host.ReceivePort.port e
  exact h0 (UScalar.eq_of_val_eq this)

end UdpLayerSim
