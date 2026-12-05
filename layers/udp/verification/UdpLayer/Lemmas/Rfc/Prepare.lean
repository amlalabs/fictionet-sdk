import UdpLayer.Lemmas.Rfc.OtherAddr

/-! # `prepare`

`prepare_spec`: what `prepare` gives when no IP SEND error waits: it leaves
the rows untouched and gives none (every send queue is empty, or the next
datagram is not sendable, left for `pull` to refuse up) or the next datagram.
`fits_false_rfc` and `unsendable_rfc` read a datagram that may not go as
`rfc/udp`'s; the notations `ipOf`, `rowsLaw`, `txInv` and `hostAddr` are
those of `send_rfc`'s statement. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `prepare` gives when `send_error = none`: it leaves the rows
untouched, and returns either `none` (every send queue is empty, or the next
datagram is not sendable, left for `pull` to refuse up) or the first datagram
of a socket it may send: from the source `resolved` gives, not initializing,
or, for a datagram that names 0.0.0.0 under its socket's bootstrap permission
while the socket holds it (`sendable_unspecified`), from 0.0.0.0 and
initializing. -/
theorem prepare_spec
    (b : Bootstrap)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (hlaw : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst) (n : Usize)
    (self : Udp X M P R AD) (hmode : self.bootstrap.mode = b) (now : U64)
    (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n) (hse : self.send_error = none)
    (hdef : self.deferred_at = core.num.U64.MAX)
    (hinv : ∀ i s, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok (some s) → TxInv mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst s.tx) :
    ∃ o self1, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare { mem with BOOTSTRAP := ok b } self now = ok (o, self1) ∧
      self1.rows = self.rows ∧ self1.turn = self.turn ∧ self1.source4 = self.source4 ∧
      self1.source6 = self.source6 ∧ self1.size4_max = self.size4_max ∧
      self1.size6_max = self.size6_max ∧ self1.send_error = self.send_error ∧
      self1.send_error_at = self.send_error_at ∧ self1.addresses = self.addresses ∧
      self1.bootstrap = self.bootstrap ∧
      match o with
      | none =>
          (∀ i s, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self1.rows i = ok (some s) → s.tx.len = 0#usize) ∨
          ∃ at' s met m, at'.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self1.rows at' = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.tx.meta = ok met ∧
            met.val[s.tx.start.val]? = some m ∧
            ((unspecOf m.entry && acquiringOf b) = false ∧
              Udp.sendable { mem with BOOTSTRAP := ok b } self m = ok false ∨
             (unspecOf m.entry && acquiringOf b) = true ∧
              (¬ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n m ∨
               fits_family m.remote m.len self.size4_max self.size6_max = ok false))
      | some h => ∃ at' s met m i rq, self1.chosen = at' ∧ at'.val < n.val ∧
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self1.rows at' = ok (some s) ∧ s.tx.len ≠ 0#usize ∧
          mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.tx.meta = ok met ∧ met.val[s.tx.start.val]? = some m ∧
          HEADER + m.len = ok i ∧ h = ⟨i, rq, 0#usize⟩ ∧
          ((unspecOf m.entry && acquiringOf b) = false ∧
            Udp.sendable { mem with BOOTSTRAP := ok b } self1 m = ok true ∧
            (∃ addrR, resolved m.local self1.source4 self1.source6 = ok addrR ∧
              send_of addrR m.remote m.entry i false = ok rq) ∨
           (unspecOf m.entry && acquiringOf b) = true ∧
            BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst self1.rows n m ∧
            fits_family m.remote m.len self1.size4_max self1.size6_max = ok true ∧
            send_of m.local m.remote m.entry i true = ok rq) := by
  have hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hlaw.1 self.rows i
    exact ⟨o, h⟩
  set a0 : Usize := if self.turn < n then self.turn else 0#usize with ha0
  obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := X) ({ mem with BOOTSTRAP := ok b }) self.rows n a0.val hrow n.val a0 0#usize
    (by simp) (by simp) (fun h => by
      simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
      rw [Nat.mod_eq_of_lt]
      rw [ha0]; split
      · scalar_tac
      · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
  dsimp only at hm
  have hns : Udp.next_sender { mem with BOOTSTRAP := ok b } self = ok r := by
    unfold Udp.next_sender
    simp only [hn, bind_ok]
    rw [show (if self.turn < n then ok self.turn else ok 0#usize : Result Usize) = ok a0 by
      rw [ha0]; split <;> rfl, bind_ok, hr]
  rcases r with _ | at'
  · refine ⟨none, { self with chosen := core.num.Usize.MAX }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ?_⟩
    · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      simp [hse, hdef, hns]
    · intro i s hi hs
      obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
      exact hm k (by simp) hk i hkv.symm s hs
  · obtain ⟨hatn, s, hs, hne⟩ := hm
    obtain ⟨met, -, hmet, -, -⟩ := hM s.tx.meta
    obtain ⟨pay, -, hpay, -, -⟩ := hP s.tx.payload
    have hti := hinv at' s hatn hs
    obtain ⟨hl, hst, hk⟩ := hti met pay hmet hpay
    have hne' : s.tx.len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
    have hst' := hst hne'
    have hfront := front_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s.tx met hmet hne hst'
    have hfirst : Udp.first { mem with BOOTSTRAP := ok b } self at' =
        ok (some (met.val[s.tx.start.val]'hst')) := by
      unfold Udp.first
      simp [hs, hfront]
    set m := met.val[s.tx.start.val]'hst' with hmdef
    have hmm : met.val[s.tx.start.val]? = some m := by
      rw [hmdef]; simp [List.getElem?_eq_getElem hst']
    have hus := unspecified_source_spec mem b m self.bootstrap hmode
    obtain ⟨f, hf, hfv⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
    have hsmall : f = true → m.len.val + 8 ≤ Udp.maxLength := hfv
    cases hu : (unspecOf m.entry && acquiringOf b)
    · rw [hu] at hus
      obtain ⟨c, hc, hcv⟩ := sendable_spec ({ mem with BOOTSTRAP := ok b }) self m
      cases c
      · refine ⟨none, { self with chosen := core.num.Usize.MAX }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨at', s, met, m, hatn, hs, hne, hmet, hmm, Or.inl ⟨hu, hc⟩⟩⟩
        unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        simp [hse, hdef, hns, hfirst, hus, hc]
      · have hfit : f = true := by
          have := (hcv.1 rfl).2; rw [hf, Result.ok.injEq] at this; exact this
        have hsm := hsmall hfit
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
          simp only [Udp.maxLength] at hsm; simp only [HEADER]; scalar_tac))
        obtain ⟨addrR, haddrR⟩ := resolved_spec m.local self.source4 self.source6
        obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
          unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
        obtain ⟨rq, hrq⟩ : ∃ rq, send_of addrR m.remote m.entry i false = ok rq := by
          unfold send_of; split <;> simp [hl]
        refine ⟨some ⟨i, rq, 0#usize⟩, { self with chosen := at' }, ?_, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, at', s, met, m, i, rq, rfl, hatn, hs, hne, hmet, hmm, hi, rfl,
          Or.inl ⟨hu, ?_, addrR, haddrR, hrq⟩⟩
        · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          simp [hse, hdef, hns, hfirst, hus, hc, haddrR, hi, hrq]
        · obtain ⟨c', hc', hcv'⟩ := sendable_spec ({ mem with BOOTSTRAP := ok b }) { self with chosen := at' } m
          rw [hc', hcv'.2 (hcv.1 rfl)]
    · rw [hu] at hus
      obtain ⟨c, hsu, hcv⟩ := sendable_unspecified_spec mem b self hmode m n hn hrow
      cases c
      · have hnot : ¬ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n m ∨
            fits_family m.remote m.len self.size4_max self.size6_max = ok false := by
          by_cases hB : BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n m
          · right
            cases f
            · exact hf
            · exact absurd (hcv.2 ⟨hu, hB, hf⟩) (by simp)
          · exact Or.inl hB
        refine ⟨none, { self with chosen := core.num.Usize.MAX }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨at', s, met, m, hatn, hs, hne, hmet, hmm, Or.inr ⟨hu, hnot⟩⟩⟩
        unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        simp [hse, hdef, hns, hfirst, hus, Udp.prepare_unspecified, hsu]
      · obtain ⟨-, hB, hfit⟩ := hcv.1 rfl
        have hsm := hsmall (by rw [hf, Result.ok.injEq] at hfit; exact hfit)
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
          simp only [Udp.maxLength] at hsm; simp only [HEADER]; scalar_tac))
        obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
          unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
        obtain ⟨rq, hrq⟩ : ∃ rq, send_of m.local m.remote m.entry i true = ok rq := by
          unfold send_of; split <;> simp [hl]
        refine ⟨some ⟨i, rq, 0#usize⟩, { self with chosen := at' }, ?_, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, at', s, met, m, i, rq, rfl, hatn, hs, hne, hmet, hmm, hi, rfl,
          Or.inr ⟨hu, hB, hfit, hrq⟩⟩
        unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        simp [hse, hdef, hns, hfirst, hus, Udp.prepare_unspecified, hsu, hi, hrq]

/-- A source `source_ok` accepts, as `resolved` gives it: of the remote's
family, and the interface's nonzero non-group address. -/
theorem source_facts (l r : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128)
    (hok : source_ok l r s4 s6 = ok true) (x : fictionet_core.addresses.Address)
    (hx : resolved l s4 s6 = ok x) :
    (∃ A, SameIp x r A) ∧
      (match (generalizing := false) x with
          | .V4 u => core.num.U32.from_be_bytes u = s4 ∧ s4 ≠ 0#u32
          | .V6 u => core.num.U128.from_be_bytes u = s6 ∧ s6 ≠ 0#u128) ∧
        (toAddress x).groupAddress = false ∧ (toAddress x).zero = false := by
  unfold source_ok at hok
  rcases l with a | a <;> rcases r with y | y
  · obtain ⟨g, hg, -⟩ := group4_spec s4
    simp only [lift, bind_ok, hg, Result.ok.injEq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq, Bool.or_eq_true] at hok
    obtain ⟨⟨hs40, hgf⟩, hn⟩ := hok
    have hxv : x = .V4 (core.num.U32.to_be_bytes s4) ∨ (x = .V4 a ∧ core.num.U32.from_be_bytes a = s4) := by
      unfold resolved fictionet_core.addresses.Address.v4 at hx
      by_cases h0 : core.num.U32.from_be_bytes a = 0#u32
      · simp only [lift, bind_ok, h0, ↓reduceIte, Result.ok.injEq] at hx
        exact Or.inl hx.symm
      · simp only [lift, bind_ok, h0, ↓reduceIte, Result.ok.injEq] at hx
        rcases hn with hn | hn
        · exact absurd hn h0
        · exact Or.inr ⟨hx.symm, hn⟩
    have hnum : ∃ u, x = .V4 u ∧ core.num.U32.from_be_bytes u = s4 := by
      rcases hxv with h | ⟨h, hn⟩
      · exact ⟨_, h, from_to_u32 s4⟩
      · exact ⟨a, h, hn⟩
    obtain ⟨u, rfl, hu⟩ := hnum
    refine ⟨⟨.v4 (octs u.val) (octs y.val) (by simp) (by simp), rfl, rfl⟩, ⟨hu, hs40⟩, ?_, ?_⟩
    · obtain ⟨g2, hg2, hg2v⟩ := group_spec (.V4 u)
      simp only [lift, bind_ok, hu, hg, Result.ok.injEq] at hg2
      rw [← hg2v, ← hg2]
      simpa using hgf
    · cases hz : (toAddress (.V4 u)).zero
      · rfl
      · exfalso
        apply hs40
        apply UScalar.eq_of_val_eq
        rw [← hu, CodecMeaning.u32_from_be_bytes]
        have hall : ∀ b ∈ u.val, b = 0#u8 := by
          intro b hb
          have hmem : (⟨b.bv⟩ : UInt8) ∈ octs u.val := List.mem_map.2 ⟨b, hb, rfl⟩
          simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, List.all_eq_true,
            beq_iff_eq] at hz
          have h0 := hz _ hmem
          apply UScalar.eq_of_val_eq
          simpa [UInt8.toNat] using h0
        have hlist : u.val = List.replicate 4 0#u8 := List.eq_replicate_iff.2 ⟨u.property, hall⟩
        rw [hlist]; decide
  · simp at hok
  · simp at hok
  · obtain ⟨g, hg, -⟩ := group6_spec s6
    simp only [lift, bind_ok, hg, Result.ok.injEq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq, Bool.or_eq_true] at hok
    obtain ⟨⟨hs0, hgf⟩, hn⟩ := hok
    have hxv : x = .V6 (core.num.U128.to_be_bytes s6) ∨
        (x = .V6 a ∧ core.num.U128.from_be_bytes a = s6) := by
      unfold resolved fictionet_core.addresses.Address.v6 at hx
      by_cases h0 : core.num.U128.from_be_bytes a = 0#u128
      · simp only [lift, bind_ok, h0, ↓reduceIte, Result.ok.injEq] at hx
        exact Or.inl hx.symm
      · simp only [lift, bind_ok, h0, ↓reduceIte, Result.ok.injEq] at hx
        rcases hn with hn | hn
        · exact absurd hn h0
        · exact Or.inr ⟨hx.symm, hn⟩
    have hnum : ∃ u, x = .V6 u ∧ core.num.U128.from_be_bytes u = s6 := by
      rcases hxv with h | ⟨h, hn⟩
      · exact ⟨_, h, from_to_u128 s6⟩
      · exact ⟨a, h, hn⟩
    obtain ⟨u, rfl, hu⟩ := hnum
    refine ⟨⟨.v6 (octs u.val) (octs y.val) (by simp) (by simp), rfl, rfl⟩, ⟨hu, hs0⟩, ?_, ?_⟩
    · obtain ⟨g2, hg2, hg2v⟩ := group_spec (.V6 u)
      simp only [lift, bind_ok, hu, hg, Result.ok.injEq] at hg2
      rw [← hg2v, ← hg2]
      simpa using hgf
    · cases hz : (toAddress (.V6 u)).zero
      · rfl
      · exfalso
        apply hs0
        apply UScalar.eq_of_val_eq
        rw [← hu, CodecMeaning.u128_from_be_bytes]
        have hall : ∀ b ∈ u.val, b = 0#u8 := by
          intro b hb
          have hmem : (⟨b.bv⟩ : UInt8) ∈ octs u.val := List.mem_map.2 ⟨b, hb, rfl⟩
          simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, List.all_eq_true,
            beq_iff_eq] at hz
          have h0 := hz _ hmem
          apply UScalar.eq_of_val_eq
          simpa [UInt8.toNat] using h0
        have hlist : u.val = List.replicate 16 0#u8 := List.eq_replicate_iff.2 ⟨u.property, hall⟩
        rw [hlist]; decide

theorem checksumAddrs_eq (A : Udp.IpAddrs) : ({ addrs := A } : Udp.SendCtx).checksumAddrs = A := by
  cases A <;> rfl

set_option quotPrecheck false in
/-- The translated addresses given to IP are the spec's IP addresses. -/
scoped notation:max "ipOf " src:max dst:max A:max =>
  match (generalizing := false) src, dst, A with
  | fictionet_core.addresses.Address.V4 s, fictionet_core.addresses.Address.V4 d,
      Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | fictionet_core.addresses.Address.V6 s, fictionet_core.addresses.Address.V6 d,
      Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | _, _, _ => False

theorem ipOf_eq (src dst : fictionet_core.addresses.Address) (A : Udp.IpAddrs) :
    (ipOf src dst A) = SameIp src dst A := by
  rcases src with ⟨_⟩ | ⟨_⟩ <;> rcases dst with ⟨_⟩ | ⟨_⟩ <;> cases A <;> rfl

/-- A datagram that `fits_family` refuses does not fit by `rfc/udp`'s
`SendFits`, for any send it stands for. -/
theorem fits_false_rfc (m : Meta) (z4 z6 : Usize)
    (hnf : fits_family m.remote m.len z4 z6 = ok true → False) :
    ∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
      req.destination.isV4 = (match (generalizing := false) m.remote with
        | .V4 _ => true | .V6 _ => false) →
      req.data.length = m.len.val → req.options = [] → req.srcPort < 65536 →
      req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
      f.mmsS = (match (generalizing := false) m.remote with
        | .V4 _ => z4.val | .V6 _ => z6.val) →
      ¬ Udp.Host.SendFits f req := by
  intro f req h1 h2 h3 h4 h5 h6 hroute h7 hfits
  obtain ⟨b3, hb3, hb3v⟩ : ∃ b3, fits_family m.remote m.len z4 z6 = ok b3 ∧
      (b3 = true ↔ Udp.Host.SendFits f req) := by
    revert h1 h7
    rcases m.remote with a | a <;> intro h1 h7
    · exact UdpLayerSend.fits_family_rfc (.V4 a) m.len z4 z6 f req h1 h2
        h3 hroute h4 h5 h6 h7
    · exact UdpLayerSend.fits_family_rfc (.V6 a) m.len z4 z6 f req h1 h2
        h3 hroute h4 h5 h6 h7
  exact hnf (by rw [hb3, hb3v.2 hfits])

theorem unsendable_rfc
    (self : Udp X M P R AD) (m : Meta) (h : Udp.sendable mem self m = ok false) :
    source_ok m.local m.remote self.source4 self.source6 = ok false ∨
      ∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
        req.destination.isV4 = (match (generalizing := false) m.remote with
          | .V4 _ => true | .V6 _ => false) →
        req.data.length = m.len.val → req.options = [] → req.srcPort < 65536 →
        req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
        f.mmsS = (match (generalizing := false) m.remote with
          | .V4 _ => self.size4_max.val | .V6 _ => self.size6_max.val) →
        ¬ Udp.Host.SendFits f req := by
  have hbv := sendable_iff mem self m false h
  obtain ⟨c, hc⟩ := source_ok_ok m.local m.remote self.source4 self.source6
  cases c
  · exact Or.inl hc
  · right
    exact fits_false_rfc m self.size4_max self.size6_max (fun hf => by
      have := hbv.2 ⟨Or.inr hc, hf⟩; cases this)


set_option quotPrecheck false in
/-- The rows read back what is written back (`RowsLaw`). -/
scoped notation:max "rowsLaw " r:max =>
  (∀ t i, ∃ o back, fictionet_core.layer.Rows.row r t i = ok o ∧
    fictionet_core.layer.Rows.row_mut r t i = ok (o, back)) ∧
  ∀ t i s back, fictionet_core.layer.Rows.row_mut r t i = ok (some s, back) → ∀ s',
    fictionet_core.layer.Rows.count r (back (some s')) = fictionet_core.layer.Rows.count r t ∧
    ∀ j, fictionet_core.layer.Rows.row r (back (some s')) j =
      if j = i then ok (some s') else fictionet_core.layer.Rows.row r t j

set_option quotPrecheck false in
/-- A send queue's integrity (`TxInv`). -/
scoped notation:max "txInv " rm:max rp:max q:max =>
  ∀ met pay, core.convert.AsRef.as_ref rm (Queue.meta q) = ok met →
    core.convert.AsRef.as_ref rp (Queue.payload q) = ok pay →
    (Queue.len q).val ≤ Slice.length met ∧
    ((Queue.len q).val ≠ 0 → (Queue.start q).val < Slice.length met) ∧
    ∀ k, k < (Queue.len q).val → ∀ m ∈ met.val[((Queue.start q).val + k) % Slice.length met]?,
      (Meta.offset m).val + (Meta.len m).val ≤ Slice.length pay ∧
        ∃ sp sc t hl df, Meta.entry m = Entry.Outbound sp sc t hl df

set_option quotPrecheck false in
/-- Core's address as `rfc/udp`'s host address. -/
scoped notation:max "hostAddr " x:max =>
  match (generalizing := false) x with
  | fictionet_core.addresses.Address.V4 u => Udp.Host.Address.v4 (octs u.val) (by simp)
  | fictionet_core.addresses.Address.V6 u => Udp.Host.Address.v6 (octs u.val) (by simp)

theorem hostAddr_eq (x : fictionet_core.addresses.Address) : (hostAddr x) = toAddress x := by
  rcases x with _ | _ <;> rfl

end UdpLayerRfc
