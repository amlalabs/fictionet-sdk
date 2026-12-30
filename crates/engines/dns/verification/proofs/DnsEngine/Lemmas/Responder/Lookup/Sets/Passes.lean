import DnsEngine.Effect.Responder.Resolve.Addresses
import Library
import DnsEngine.Effect.Responder.Resolve.LookedUp
import DnsEngine.Effect.Responder.Resolve.Target
import DnsEngine.Effect.Responder.Resolve.SameAsRow
import DnsEngine.Effect.Codec.Span
import DnsEngine.Lemmas.Responder.Lookup.Sets.Base
import DnsEngine.Lemmas.Responder.Lookup.Sets.SameKind

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupSets
variable {M Z R B O S X : Type}

/-! ## The target of an RR's additional section processing -/

theorem SRV_val : responder.store.SRV.val = 33 := DnsEffect.Responder.Store.SRV_val

theorem usize_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val := by
  obtain ⟨c, hc, -⟩ := Library.ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨c, hc, add_val hc⟩

theorem kind_ne {k : U16} {n : Nat} (hk : k.val = n) (c : U16) (m : Nat) (hc : c.val = m) (h : n ≠ m) :
    k ≠ c :=
  fun e => h (by rw [← hk, ← hc, e])


/-- `target` on a reply row: for an RR with an additional section target
(`Dns.additionalTarget`), it finds that name in the stage, with the same
choice of AAAA. -/
theorem target_spec (st : Slice U8) {k : Nat} {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR}
    (hr : RowFlat (st.val.take k) r x) (hmax : st.length ≤ Usize.max) {nm : Dns.Name} {six : Bool}
    (ht : Dns.additionalTarget x = some (nm, six)) :
    ∃ t : Usize, responder.resolve.target r.kind st r.data.start = ok (some (t, six)) ∧ nm.Valid ∧
      Dns.Wire.At (wireOf (st.val.take k)) t.val nm.flat := by
  have htype := hr.type_eq; have hdend := hr.data_end; have hdat := hr.data_at
  have hdle := hr.data_le; have hfits := hr.rdata_fits
  have hlk : (st.val.take k).length ≤ Usize.max := by
    have : (st.val.take k).length ≤ st.val.length := by simp
    have : st.length = st.val.length := rfl
    omega
  have hNS := DnsResponderStore.NS_val
  unfold Dns.additionalTarget at ht
  split at ht
  · rename_i n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).ns hfm
    have hK : r.kind = responder.store.NS := kind_eq (by rw [← htype, hT]) responder.store.NS hNS
    exact ⟨r.data.start, (DnsEffect.Responder.Resolve.target_effect _ _ _ _).mpr (.ns hK), hfits, hdat⟩
  · rename_i p n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).mx hfm
    have hK : r.kind = responder.store.MX := kind_eq (by rw [← htype, hT]) responder.store.MX MX_val
    have h1 := kind_ne (by rw [← htype, hT]) responder.store.NS 2 hNS (by omega)
    simp only [Dns.flatRData] at hdat hdend
    have hbl : (Dns.beBytes 2 p.val).length = 2 := by simp []
    obtain ⟨-, hat2⟩ := Dns.Wire.at_append.mp hdat
    rw [hbl] at hat2
    have hfp := DnsResponderLookupExact.flat_pos n
    have h2 : (2#usize).val = 2 := by simp
    obtain ⟨t, ht2, htv⟩ := Library.usize_add_ok r.data.start 2#usize (by
      have : r.data.end.val ≤ (st.val.take k).length := hdle
      simp only [List.length_append, hbl] at hdend
      rw [h2]; omega)
    have hkv : r.kind.val = 15 := by rw [← htype, hT]
    exact ⟨t, (DnsEffect.Responder.Resolve.target_effect _ _ _ _).mpr
      (.mx h1 (by unfold DnsEffect.Responder.Resolve.mailKind; omega) hK (by rw [htv, h2])), hfits,
      by rw [htv, h2]; exact hat2⟩
  · rename_i n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).mb hfm
    have hkv : r.kind.val = 7 := by rw [← htype, hT]
    have h1 := kind_ne (by rw [← htype, hT]) responder.store.NS 2 hNS (by omega)
    exact ⟨r.data.start, (DnsEffect.Responder.Resolve.target_effect _ _ _ _).mpr (.mail h1 (Or.inr (Or.inr hkv))),
      hfits, hdat⟩
  · rename_i n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).md hfm
    have hkv : r.kind.val = 3 := by rw [← htype, hT]
    have h1 := kind_ne (by rw [← htype, hT]) responder.store.NS 2 hNS (by omega)
    exact ⟨r.data.start, (DnsEffect.Responder.Resolve.target_effect _ _ _ _).mpr (.mail h1 (Or.inl hkv)),
      hfits, hdat⟩
  · rename_i n hrd
    simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
    rw [hrd] at hfits hdat hdend
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    have hT := (fmt_kind _ _).mf hfm
    have hkv : r.kind.val = 4 := by rw [← htype, hT]
    have h1 := kind_ne (by rw [← htype, hT]) responder.store.NS 2 hNS (by omega)
    exact ⟨r.data.start, (DnsEffect.Responder.Resolve.target_effect _ _ _ _).mpr (.mail h1 (Or.inr (Or.inl hkv))),
      hfits, hdat⟩
  · rename_i f n hrd
    split at ht
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨e1, e2⟩ := ht; rw [← e1, ← e2]
      obtain ⟨h33, hne⟩ := hc
      rw [hrd] at hfits hdat hdend
      generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
      rw [h33, rdataFormat_srv] at hfm
      split at hfm
      · subst hfm
        obtain ⟨hv, ⟨hf6, -⟩, -⟩ := hfits
        have hv1 : n.Valid := hv n (by simp)
        simp only [Dns.flatRData, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hdat hdend
        obtain ⟨-, hat2⟩ := Dns.Wire.at_append.mp hdat
        rw [hf6] at hat2
        have hfp := DnsResponderLookupExact.flat_pos n
        have h6 : (6#usize).val = 6 := by simp
        obtain ⟨t, ht2, htv⟩ := Library.usize_add_ok r.data.start 6#usize (by
          have : r.data.end.val ≤ (st.val.take k).length := hdle
          simp only [List.length_append, hf6] at hdend
          rw [h6]; omega)
        have hat2' : Dns.Wire.At (wireOf (st.val.take k)) t.val n.flat := by rw [htv, h6]; exact hat2
        -- the first octet of a name other than the root is its first label's length
        obtain ⟨l, ls, rfl⟩ : ∃ l ls, n = l :: ls := by
          cases n with
          | nil => exact absurd rfl hne
          | cons l ls => exact ⟨l, ls, rfl⟩
        have hl : 1 ≤ l.length ∧ l.length ≤ 63 := hv1.1 l (by simp)
        have hat3 : Dns.Wire.At (wireOf st.val) t.val (Dns.Name.flat (l :: ls)) :=
          at_prefix (List.take_prefix _ _) hat2'
        have h0 : 0 < (Dns.Name.flat (l :: ls)).length := DnsResponderLookupExact.flat_pos _
        obtain ⟨c, hc1, hcv⟩ := DnsResponderStore.octet_spec st t
        have hoc := Dns.Wire.at_octet hat3 h0
        simp only [Nat.add_zero] at hoc
        have hcz : ¬ c.val = 0 := by
          intro hc0
          rw [hc0, hoc] at hcv
          have hfirst : (Dns.Name.flat (l :: ls))[0]'h0 = l.length.toUInt8 := by
            simp [Dns.Name.flat]
          rw [hfirst, Dns.Wire.toUInt8_toNat (by omega)] at hcv
          omega
        have hK : r.kind = responder.store.SRV := kind_eq (by rw [← htype, h33]) responder.store.SRV SRV_val
        have h1 := kind_ne (by rw [← htype, h33]) responder.store.NS 2 hNS (by omega)
        have h15 := kind_ne (by rw [← htype, h33]) responder.store.MX 15 MX_val (by omega)
        have hkv : r.kind.val = 33 := by rw [← htype, h33]
        have hceq : c = (if t.val < st.val.length then st.val[t.val]! else 0#u8) :=
          DnsEffect.Lib.ok_inj (hc1.symm.trans (DnsEffect.Responder.Resolve.octet_eq st t))
        have named : DnsEffect.Responder.Resolve.octetAt st t.val ≠ 0 := by
          rw [← DnsEffect.Responder.Resolve.octet_val st t.val c hceq]; exact hcz
        exact ⟨t, (DnsEffect.Responder.Resolve.target_effect _ _ _ _).mpr
          (.srv h1 (by unfold DnsEffect.Responder.Resolve.mailKind; omega) h15 hK (by rw [htv, h6]) named),
          hv1, hat2'⟩
      · subst hfm
        obtain ⟨-, hl, -⟩ := hfits
        simp [Dns.Wire.ExtLayout] at hl
    · simp at ht
  · simp at ht


/-! ## The passes of additional section processing -/

/-- `addresses_of`'s walk keeps whatever adding a glue or other address that
the server may use (`use`) keeps. -/
theorem addresses_of_walk_keep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} (t : Usize) (six : Bool) (cls : U16)
    (part : responder.resolve.Part) (hpart : part = .Glue ∨ part = .Extra) (use : Dns.RR → Prop)
    (P : Secs → Prop) (hP : ∀ L y, use y → P L → P (L.add part y)) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      DnsResponderLookupNegative.AInv MI config held ph A s rp →
      rank ph ≤ rank part → UsableNow MI s = use → (∀ L, Built MI s rp L → P L) →
      DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part s rp i r s' rp' →
      r = .Ok () → ∀ L, Built MI s' rp' L → P L := by
  have hp1 : 1 ≤ rank part := by rcases hpart with rfl | rfl <;> simp [rank]
  intro ph s rp i r s' rp' hI hph huse hS w
  induction w generalizing ph with
  | done past => exact fun _ => hS
  | pass at_ step rest ih => exact ih ph hI hph huse hS
  | present at_ rrset record inReply step rest ih => exact ih ph hI hph huse hS
  | @added s s1 s' rp rp1 rp' i i1 d row res at_ rrset record add step rest ih =>
    cases at_ with
    | wanted lt read wanted octets view owner usable =>
      obtain ⟨L0, hr0⟩ := hI.rows
      have hb0 := hr0.built; have ho0 := hr0.isOpen
      have _hadd := DnsResponderLookupNegative.add_ainv MI hlaw hI part hph hp1 i .Own []
        lt (fun a l h => by cases h) (addrRow_of_test MI hlaw hI.good part i lt read wanted) add
      obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
      obtain ⟨hil, y, hA'⟩ := DnsResponderLookupTail.added_at MI hlaw hI.good rp L0 part i .Own [] lt hb0
        (open_mono ho0 hph) (fun a l h => by cases h) add
      have hbL' : Built MI s1 rp1 (L0.add part y) := hA'.built
      obtain ⟨_, y', hrec, hrow⟩ := row_view MI hlaw (hI.good.toW MI none) i lt
      obtain rfl : y' = y := Option.some.inj (hrow.rr.symm.trans hA'.rr)
      obtain rfl := DnsEffect.Lib.ok_inj (hrec.symm.trans read)
      have hu : use y' := huse ▸ (usable_rfc MI hlaw hI.good hil hrow (address_of_wanted hrow.rr wanted) usable).mp rfl
      have hS1 : ∀ L, Built MI s1 rp1 L → P L := fun L hb => by
        rw [← DnsResponderLookupNegative.built_unique hbL' hb]; exact hP L0 y' hu (hS L0 hb0)
      exact ih part I1 le_rfl ((usableNow_keeps _hadd.moves.keeps).trans huse) hS1
  | full at_ rrset record add => exact fun h => by cases h

theorem addrPart_cases (glue : Bool) : addrPart glue = .Glue ∨ addrPart glue = .Extra := by
  unfold addrPart; split <;> simp

theorem addresses_of_keep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) (t : Usize) (six : Bool) (cls : U16)
    (glue : Bool) (hph : rank ph ≤ rank (addrPart glue)) (P : Secs → Prop)
    (hP : ∀ L y, UsableNow MI s y → P L → P (L.add (addrPart glue) y)) (hS : ∀ L, Built MI s rp L → P L) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    r = .Ok () → ∀ L, Built MI s' rp' L → P L :=
  addresses_of_walk_keep MI hlaw t six cls _ (addrPart_cases glue) _ P hP ph s rp 0#usize r s' rp' hI hph rfl hS
    ((DnsEffect.Responder.Resolve.addresses_of_effect MI s rp t six cls glue r s' rp').mp h)

theorem addresses_of_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) (hRC : RC held sig A) (t : Usize) (six : Bool)
    (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue)) (n : Dns.Name) (hnv : n.Valid)
    (hS : DnsResponderLookupExact.StagedName MI s rp t n) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    r = .Ok () → ∀ L, Built MI s' rp' L →
      AddrsIn (UsableNow MI s) (recordRows MI s) (octetsOf MI s) n six cls L s.records_len.val :=
  addresses_of_walk_addrs MI hlaw t six cls _ (addrPart_cases glue) n hnv _ _ _ hRC ph s rp 0#usize r s' rp'
    hI hph rfl rfl rfl hS (fun L _ j _ hj0 => absurd hj0 (by simp))
    ((DnsEffect.Responder.Resolve.addresses_of_effect MI s rp t six cls glue r s' rp').mp h)

/-- Every A RR (and with `six` every AAAA RR) the server may use for `nm` in
the CLASS of `x` has a copy in the answer or additional section of `L`
(`Dns.AdditionalAddresses` for one target). -/
def AddrAt (use : Dns.RR → Prop) (L : Secs) (x : Dns.RR) (nm : Dns.Name) (six : Bool) : Prop :=
  ∀ a, use a → Dns.Name.Equiv a.name nm → a.rclass = x.rclass →
    (a.type.val = 1 ∨ (six = true ∧ a.type.val = 28)) → ∃ y ∈ L.an ++ L.gl ++ L.ex, Dns.SameRR y a

theorem addrAt_mono {use : Dns.RR → Prop} {L L' : Secs} {x : Dns.RR} {nm : Dns.Name} {six : Bool}
    (h : AddrAt use L x nm six) (hL : ∀ y, y ∈ L.an ++ L.gl ++ L.ex → y ∈ L'.an ++ L'.gl ++ L'.ex) :
    AddrAt use L' x nm six := fun a ha hn hc ht => by
  obtain ⟨y, hy, hya⟩ := h a ha hn hc ht; exact ⟨y, hL y hy, hya⟩

theorem addrAt_of (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X}
    {nm : Dns.Name} {six : Bool} {cls : U16} {L : Secs}
    (h : AddrsIn (UsableNow MI s) (recordRows MI s) (octetsOf MI s) nm six cls L s.records_len.val)
    (hlen : (recordRows MI s).length = s.records_len.val) {x : Dns.RR} (hcx : x.rclass.val = cls.val) :
    AddrAt (UsableNow MI s) L x nm six := fun a hu hn hc ht => by
  have ha := hu.1
  simp only [dataOf, List.mem_filterMap] at ha
  obtain ⟨r, hr, hra⟩ := ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  exact h j hj (by omega) a hra hu (by rw [hc]; exact hcx) hn ht

/-- Which targets a pass takes: an NS RR's target at or below its owner for
the glue pass, every other one for the next, all for `Pick.All`. -/
def PickOk (pick : responder.resolve.Pick) (x : Dns.RR) (nm : Dns.Name) : Prop :=
  match pick with
  | .Glue => x.type.val = 2 ∧ Dns.Name.AtOrBelow nm x.name
  | .NotGlue => ¬ (x.type.val = 2 ∧ Dns.Name.AtOrBelow nm x.name)
  | .All => True

/-- The RRs `X[j]` for `fr ≤ j < bound` whose target the pass takes have
their addresses in `L`. -/
def TargetsIn (use : Dns.RR → Prop) (pick : responder.resolve.Pick) (X : List Dns.RR) (L : Secs)
    (fr bound : Nat) : Prop :=
  ∀ j (hj : j < X.length), fr ≤ j → j < bound → ∀ nm six, Dns.additionalTarget (X[j]'hj) = some (nm, six) →
    PickOk pick (X[j]'hj) nm → AddrAt use L (X[j]'hj) nm six

/-- What a pass keeps of the reply: the answer and authority sections, the
addresses found so far, and that the server may use every one it added. -/
structure PassKeeps (use : Dns.RR → Prop) (pick : responder.resolve.Pick) (A NS : List Dns.RR) (fr n : Nat)
    (L : Secs) : Prop where
  an : L.an = A
  ns : L.ns = NS
  targets : TargetsIn use pick (A ++ NS) L fr n
  added : ∀ y ∈ L.gl ++ L.ex, use y

theorem passKeeps_add {use : Dns.RR → Prop} {pick : responder.resolve.Pick} {A NS : List Dns.RR} {fr n : Nat}
    {part : responder.resolve.Part} (hpart : part = .Glue ∨ part = .Extra) (L : Secs) (y : Dns.RR) (hy : use y)
    (h : PassKeeps use pick A NS fr n L) : PassKeeps use pick A NS fr n (L.add part y) where
  an := by rcases hpart with rfl | rfl <;> exact h.an
  ns := by rcases hpart with rfl | rfl <;> exact h.ns
  targets := fun j hj h1 h2 nm six hat hp => addrAt_mono (h.targets j hj h1 h2 nm six hat hp) fun x hx => by
    rcases hpart with rfl | rfl <;> simp [Secs.add] at hx ⊢ <;> tauto
  added := fun x hx => by
    have : x = y ∨ x ∈ L.gl ++ L.ex := by rcases hpart with rfl | rfl <;> simp [Secs.add] at hx ⊢ <;> tauto
    exact this.elim (· ▸ hy) (h.added x)

theorem pickPart_cases (pick : responder.resolve.Pick) : pickPart pick = .Glue ∨ pickPart pick = .Extra := by
  cases pick <;> simp [pickPart]

/-- Row `n` of a reply with answer `A` and authority `NS`, before the
additional section, is the RR `(A ++ NS)[n]`. -/
theorem row_of_secs {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} {st : Slice U8} {rows : Slice fictionet_proto_dns.dns_message.Record}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
    (hb : Built MI s rp L) (n : Nat) (hn : n < L.an.length + L.ns.length) :
    ∃ (hnr : n < rows.val.length) (hx : n < (L.an ++ L.ns).length),
      RowFlat (st.val.take rp.staged.val) (rows.val[n]'hnr) ((L.an ++ L.ns)[n]'hx) := by
  obtain ⟨st', rows', _hba⟩ := hb
  have hst' := _hba.stage_ref; have hrows' := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
  rw [hst, ok.injEq] at hst'; subst hst'
  rw [hrows, ok.injEq] at hrows'; subst hrows'
  have hnr : n < rows.val.length := by
    have : rows.length = rows.val.length := rfl
    omega
  refine ⟨hnr, by simp; omega, ?_⟩
  by_cases hna : n < L.an.length
  · obtain ⟨hk, hf⟩ := forall₂_slice fA n (by omega) (by omega) hnr
    have e : (L.an ++ L.ns)[n]'(by simp; omega) = L.an[n - 0]'hk := by
      rw [List.getElem_append_left hna]; simp
    rw [e]; exact hf
  · obtain ⟨hk, hf⟩ := forall₂_slice fN n (by omega) (by omega) hnr
    have e : (L.an ++ L.ns)[n]'(by simp; omega) = L.ns[n - rp.answers.val]'hk := by
      rw [List.getElem_append_right (by omega)]; simp [hA]
    rw [e]; exact hf

/-- A row whose RR has an additional section target has one in `target`. -/
theorem target_of_none {st : Slice U8} {k : Nat} {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR}
    (hr : RowFlat (st.val.take k) r x) (hmax : st.length ≤ Usize.max)
    (ht : responder.resolve.target r.kind st r.data.start = ok none) {nm : Dns.Name} {six : Bool}
    (hat : Dns.additionalTarget x = some (nm, six)) : False := by
  obtain ⟨t, ht', -⟩ := target_spec st hr hmax hat
  rw [ht'] at ht; simp at ht

/-- The pass takes the targets it is meant to: the one `target` finds, with
`inside` saying whether an NS RR's is at or below the RR's owner. -/
theorem taken_of {st : Slice U8} {k : Nat} {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR}
    (hr : RowFlat (st.val.take k) r x) (hmax : st.length ≤ Usize.max) (pick : responder.resolve.Pick)
    {t : Usize} {six0 inside : Bool}
    (ht : responder.resolve.target r.kind st r.data.start = ok (some (t, six0)))
    (hb : r.kind = responder.store.NS → zones.below st t st r.name.wire.start = ok inside) {nm : Dns.Name} {six : Bool}
    (hat : Dns.additionalTarget x = some (nm, six)) :
    (DnsEffect.Responder.Resolve.takenB pick r.kind inside = true ↔ PickOk pick x nm) ∧ six0 = six ∧ nm.Valid ∧
      Dns.Wire.At (wireOf (st.val.take k)) t.val nm.flat := by
  obtain ⟨t', ht', hnv, hatn⟩ := target_spec st hr hmax hat
  rw [ht', ok.injEq, Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  refine ⟨?_, rfl, hnv, hatn⟩
  obtain ⟨r1, hr1⟩ := drop_of_at hatn
  obtain ⟨r2, hr2⟩ := drop_of_at hr.name_at
  obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_below_rfc st st _ _ nm x.name r1 r2 hnv hr.name_valid hr1 hr2
  have isNs : x.type.val = 2 ↔ r.kind = responder.store.NS := by
    rw [hr.type_eq, UScalar.eq_equiv, DnsResponderStore.NS_val]
  unfold DnsEffect.Responder.Resolve.takenB PickOk
  by_cases ns : r.kind = responder.store.NS
  · obtain rfl := DnsEffect.Lib.ok_inj (hc.symm.trans (hb ns))
    cases pick <;> simp [isNs, ns, ← hcv]
  · cases pick <;> simp [isNs, ns]

/-- A pass goes past a row once the row's target, if the pass takes it, has its addresses. -/
theorem PassKeeps.past {use : Dns.RR → Prop} {pick : responder.resolve.Pick} {A NS : List Dns.RR} {fr n : Nat} {L : Secs}
    (kept : PassKeeps use pick A NS fr n L) (hn : n < (A ++ NS).length)
    (new : ∀ nm six, Dns.additionalTarget (A ++ NS)[n] = some (nm, six) → PickOk pick (A ++ NS)[n] nm → AddrAt use L (A ++ NS)[n] nm six) :
    PassKeeps use pick A NS fr (n + 1) L where
  __ := kept
  targets j hj h1 h2 := by
    by_cases hjn : j = n
    · subst hjn; exact new
    · exact kept.targets j hj h1 (by omega)

/-- `addresses`' walk over rows `n` to `upto` of the answer and authority
sections: every RR there whose target the pass takes has its addresses in
the reply after it (RFC 1035 3.3, RFC 3596 3). `use` is what the server may
use. -/
theorem addresses_walk_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A NS : List Dns.RR} {sig : Prop} (hRC : RC held sig A)
    (fr upto : Usize) (pick : responder.resolve.Pick) (hup : upto.val ≤ A.length + NS.length)
    (use : Dns.RR → Prop) (Q : Secs → Prop) (hQ : ∀ L y (part : responder.resolve.Part), (part = .Glue ∨ part = .Extra) → Q L →
      Q (L.add part y)) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) r s' rp',
      DnsResponderLookupNegative.AInv MI config held ph A s rp →
      rank ph ≤ rank (pickPart pick) → fr.val ≤ n.val → UsableNow MI s = use →
      (∀ L, Built MI s rp L → PassKeeps use pick A NS fr.val n.val L ∧ Q L) →
      DnsEffect.Responder.Resolve.Addresses.Walk MI fr upto pick s rp n r s' rp' →
      r = .Ok () → ∀ L, Built MI s' rp' L → PassKeeps use pick A NS fr.val upto.val L ∧ Q L := by
  -- row `m` of the sections is the RR `(A ++ NS)[m]`
  have hrow : ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n m : Usize)
      (r : fictionet_proto_dns.dns_message.Record) (st : Slice U8),
      DnsResponderLookupNegative.AInv MI config held ph A s rp →
      (∀ L, Built MI s rp L → PassKeeps use pick A NS fr.val n.val L ∧ Q L) → m.val < upto.val →
      responder.write.Server.row MI s m = ok r →
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ hx : m.val < (A ++ NS).length, RowFlat (st.val.take rp.staged.val) r (A ++ NS)[m.val] := by
    intro ph s rp n m r st hI hP hmu read view
    obtain ⟨L0, hr0⟩ := hI.rows
    have hb0 := hr0.built; have hLA := hr0.an
    have hLN := (hP L0 hb0).1.ns
    obtain ⟨st0, rows, _hba⟩ := id hb0; have hst := _hba.stage_ref; have hrows := _hba.sections_ref
    rw [hst, ok.injEq] at view; subst view
    obtain ⟨hnr, hx0, hflat0⟩ := row_of_secs hst hrows hb0 m.val (by rw [hLA, hLN]; omega)
    rw [row_spec MI s rows hrows m (by simpa [Slice.length] using hnr), ok.injEq] at read
    subst read hLA hLN
    exact ⟨hx0, hflat0⟩
  intro ph s rp n r s' rp' hI hph hfn huse hP w
  induction w generalizing ph with
  | done past =>
    intro _ L hb
    obtain ⟨h, hq⟩ := hP L hb
    exact ⟨{ h with targets := fun j hj h1 h2 => h.targets j hj h1 (by omega) }, hq⟩
  | @noTarget s s' rp rp' n n1 r0 res at_ step rest ih =>
    cases at_ with
    | @none st lt read view target =>
      obtain ⟨hx, hflat⟩ := hrow ph s rp n n r0 _ hI hP lt read view
      have hmax := DnsResponderLookupFrame.slice_len_le st
      refine ih ph hI hph (by omega) huse (fun L hb => ?_)
      rw [step]
      exact ⟨(hP L hb).1.past hx fun nm six hat _ => (target_of_none hflat hmax target hat).elim, (hP L hb).2⟩
  | @notTaken s s' rp rp' n n1 t six inside r0 res at_ notTaken step rest ih =>
    cases at_ with
    | @some st _ _ _ lt read view target below =>
      obtain ⟨hx, hflat⟩ := hrow ph s rp n n r0 _ hI hP lt read view
      have hmax := DnsResponderLookupFrame.slice_len_le st
      refine ih ph hI hph (by omega) huse (fun L hb => ?_)
      rw [step]
      refine ⟨(hP L hb).1.past hx fun nm six hat hp => ?_, (hP L hb).2⟩
      obtain ⟨takes, -, hnv, hatn⟩ := taken_of hflat hmax pick target below hat
      -- an earlier row `m` of the pass has the target, so the reply has its addresses
      obtain ⟨m, hm⟩ | ⟨no, -⟩ := ((DnsEffect.Responder.Resolve.looked_up_effect ..).mp (notTaken (takes.mpr hp))).firstHit
      swap
      · cases no
      obtain ⟨-, seen⟩ := hm.answer
      have hmn := hm.lt
      cases seen with
      | target readM same wanted viewM names =>
        rw [view, ok.injEq] at viewM; subst viewM
        obtain ⟨p, atM, found⟩ := DnsEffect.Responder.Resolve.Addresses.At.of_wanted (stop := upto) (by omega) readM wanted
        cases atM with
        | none => cases found
        | @some _ _ _ insideM _ _ viewM targetM belowM =>
          rw [view, ok.injEq] at viewM; subst viewM
          obtain ⟨hxm, hflatM⟩ := hrow ph s rp n m _ _ hI hP (by omega) readM view
          have cls : (A ++ NS)[m.val].rclass.val = (A ++ NS)[n.val].rclass.val := by
            rw [hflatM.class_eq, hflat.class_eq, same.2]
          obtain ⟨other, hatM⟩ := target_of_same_kind hflatM targetM (by rw [hflatM.type_eq, hflat.type_eq, same.1]) cls hflat.rdata_fits hat
          obtain ⟨takesM, -, hov, hato⟩ := taken_of hflatM hmax pick targetM belowM hatM
          obtain ⟨takenM, rfl, -⟩ : DnsEffect.Responder.Resolve.takenB pick _ insideM = true ∧ _ ∧ _ := by
            simpa [DnsEffect.Responder.Resolve.Addresses.wantedOf, Option.map_eq_some_iff, Option.filter_eq_some_iff] using found
          obtain ⟨_, dropM⟩ := drop_of_at hato
          obtain ⟨_, drop⟩ := drop_of_at hatn
          obtain ⟨_, run, equal⟩ := DnsEngineNames.zones_same_name_rfc st st _ _ other nm _ _ hov hnv dropM drop
          have equal := equal.mp (DnsEffect.Lib.ok_inj (run.symm.trans names))
          exact fun a ha hn hc => (hP L hb).1.targets m.val hxm hm.from_i hmn other six hatM (takesM.mp takenM) a ha
            (eqv_trans hn (eqv_symm equal)) (hc.trans (Fin.ext cls.symm))
  | @taken s s1 s' rp rp1 rp' n n1 t six inside r0 res at_ taken fresh addrs step rest ih =>
    cases at_ with
    | @some st _ _ _ lt read view target below =>
      obtain ⟨hx, hflat⟩ := hrow ph s rp n n r0 _ hI hP lt read view
      have hmax := DnsResponderLookupFrame.slice_len_le st
      have hg := hI.good
      have hgp := DnsResponderLookupBuilt.addrPart_glueOf pick
      obtain ⟨-, hI1⟩ := DnsResponderLookupNegative.addresses_of_ainv MI hlaw hI _ _ _ _
        (by rw [hgp]; exact hph) addrs
      have hkeep := addresses_of_keep MI hlaw hI _ _ _ _ (by rw [hgp]; exact hph)
        (fun L => PassKeeps use pick A NS fr.val n.val L ∧ Q L)
        (fun L y hy hL => ⟨passKeeps_add (addrPart_cases _) L y (huse ▸ hy) hL.1, hQ L y _ (addrPart_cases _) hL.2⟩)
        (fun L hb => hP L hb) addrs
      have I1 := hI1 rfl
      rw [hgp] at I1
      obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
      have keeps := (addresses_of_moves MI hlaw _ Ls s rp _ _ _ _ le_rfl hLs addrs).keeps
      refine ih _ I1 le_rfl (by omega) ((usableNow_keeps keeps).trans huse) (fun L hb => ?_)
      rw [step]
      refine ⟨(hkeep rfl L hb).1.past hx fun nm six' hat _ => ?_, (hkeep rfl L hb).2⟩
      obtain ⟨-, hsix, hnv, hatn⟩ := taken_of hflat hmax pick target below hat
      rw [← hsix]
      have hA := addresses_of_addrs MI hlaw hI hRC _ _ _ _ (by rw [hgp]; exact hph) nm hnv
        (fun st' hst' => by rw [view, ok.injEq] at hst'; subst hst'; exact hatn) addrs rfl L hb
      exact huse ▸ addrAt_of MI hA (DnsResponderStore.recordRows_length MI (hg.toW MI none)) hflat.class_eq
  | full at_ taken fresh addrs => exact fun h => by cases h

/-- `additional`: every RR of the answer section `A` with an additional
section target has the target's addresses in the reply after it, and the
server may use every address there. -/
theorem additional_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A s rp) (hRC : RC held sig A) {s' rp'}
    (h : responder.resolve.Server.additional MI s rp = ok (.Ok (), s', rp')) :
    ∀ L, Built MI s' rp' L → (∀ x ∈ A, ∀ nm six, Dns.additionalTarget x = some (nm, six) →
      AddrAt (UsableNow MI s') L x nm six) ∧ ∀ y ∈ L.gl ++ L.ex, UsableNow MI s' y := by
  obtain ⟨L0, hr0⟩ := hI.rows
  have hb0 := hr0.built; have hLA := hr0.an
  obtain ⟨-, hg0, he0⟩ := hr0.isOpen
  have hA0 : L0.an.length = rp.answers.val := by
    obtain ⟨_, _, _hba⟩ := hb0; exact _hba.answers_len
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  rw [usableNow_keeps (additional_moves MI hlaw _ Ls s rp le_rfl hLs h).keeps]
  rw [DnsEffect.Responder.Resolve.additional_eq] at h
  have H := addresses_walk_addrs MI hlaw (NS := L0.ns) hRC 0#usize rp.answers .All
    (by rw [← hLA, hA0]; omega) _ (fun _ => True) (fun _ _ _ _ _ => trivial) .Answer s rp 0#usize _ s' rp' hI
    (by simp [rank]) le_rfl rfl (fun L hb => by
      rw [← DnsResponderLookupNegative.built_unique hb0 hb]
      exact ⟨⟨hLA, rfl, fun j hj h1 h2 => absurd h2 (by simp), by simp [hg0, he0]⟩, trivial⟩)
    ((DnsEffect.Responder.Resolve.addresses_effect MI s rp _ _ _ _ s' rp').mp h) rfl
  intro L hb
  obtain ⟨kept, -⟩ := H L hb
  refine ⟨fun x hx nm six hat => ?_, kept.added⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hjl : j < (A ++ L0.ns).length := by simp; omega
  have e : (A ++ L0.ns)[j]'hjl = A[j]'hj := List.getElem_append_left hj
  have := kept.targets j hjl (Nat.zero_le _) (by rw [← hA0, hLA]; exact hj) nm six (by rw [e]; exact hat) (by simp [PickOk])
  rw [e] at this
  exact this

theorem addrAt_add {use : Dns.RR → Prop} {part : responder.resolve.Part} (hpart : part = .Glue ∨ part = .Extra)
    {L : Secs} (y : Dns.RR) {x : Dns.RR} {nm : Dns.Name} {six : Bool} (h : AddrAt use L x nm six) :
    AddrAt use (L.add part y) x nm six :=
  addrAt_mono h fun z hz => by rcases hpart with rfl | rfl <;> simp [Secs.add] at hz ⊢ <;> tauto

/-- The end of `referral`: the glue pass, then the pass over the other
targets. Every NS RR of the authority section has its target's addresses in
the reply after it (RFC 1034 4.3.2 step 3b, RFC 9471 3.1, RFC 3596 3), and the
server may use every address there. -/
theorem referral_glue_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) (hRC : RC held sig A)
    (hph : rank ph ≤ rank .Authority) (fr upto : Usize) (hfr : fr.val = rp.answers.val)
    (hupv : upto.val = rp.answers.val + rp.authorities.val) {s1 rp1}
    (h1 : responder.resolve.Server.addresses MI s rp fr upto .Glue = ok (.Ok (), s1, rp1)) {s' rp'}
    (h : responder.resolve.Server.addresses MI s1 rp1 fr upto .NotGlue = ok (.Ok (), s', rp')) :
    ∀ L, Built MI s' rp' L → (∀ x ∈ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) →
      AddrAt (UsableNow MI s') L x nm six) ∧ ∀ y ∈ L.gl ++ L.ex, UsableNow MI s' y := by
  obtain ⟨L0, hr0⟩ := hI.rows
  have hb0 := hr0.built; have hLA := hr0.an
  obtain ⟨hg0, he0⟩ := open_mono hr0.isOpen hph
  obtain ⟨_, _, _hba⟩ := id hb0; have hA := _hba.answers_len; have hN := _hba.authorities_len
  have hph' : rank ph ≤ rank (pickPart .Glue) := hph.trans (by simp [rank, pickPart])
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hm1 := addresses_moves MI hlaw _ Ls s rp _ _ _ le_rfl hLs h1
  have use1 := usableNow_keeps hm1.keeps
  rw [usableNow_keeps (addresses_moves MI hlaw _ Ls s1 rp1 _ _ _ le_rfl (hm1.keeps.stageLen hLs hlaw) h).keeps, use1]
  have w1 := (DnsEffect.Responder.Resolve.addresses_effect MI s rp fr upto .Glue _ s1 rp1).mp h1
  have H1 := addresses_walk_addrs MI hlaw (NS := L0.ns) hRC fr upto .Glue (by rw [← hLA]; omega)
    _ (fun _ => True) (fun _ _ _ _ _ => trivial) ph s rp fr _ s1 rp1 hI hph' le_rfl rfl (fun L hb => by
      rw [← DnsResponderLookupNegative.built_unique hb0 hb]
      exact ⟨⟨hLA, rfl, fun j hj h1 h2 => absurd h2 (by omega), by simp [hg0, he0]⟩, trivial⟩) w1
  obtain ⟨-, hI1⟩ := DnsResponderLookupNegative.addresses_walk_ainv MI hlaw upto .Glue ph s rp fr _ s1 rp1
    hI hph' w1
  have I1 := hI1 rfl
  have H2 := addresses_walk_addrs MI hlaw (NS := L0.ns) hRC fr upto .NotGlue (by rw [← hLA]; omega)
    _ (fun L => TargetsIn (UsableNow MI s) .Glue (A ++ L0.ns) L fr.val upto.val)
    (fun L y part hp hL j hj h1 h2 nm six hat hpk => addrAt_add hp y (hL j hj h1 h2 nm six hat hpk))
    (pickPart .Glue) s1 rp1 fr _ s' rp' I1 (by simp [rank, pickPart]) le_rfl use1 (fun L hb => by
      obtain ⟨kept, -⟩ := H1 rfl L hb
      exact ⟨{ kept with targets := fun j hj h1 h2 => absurd h2 (by omega) }, kept.targets⟩)
    ((DnsEffect.Responder.Resolve.addresses_effect MI s1 rp1 fr upto .NotGlue _ s' rp').mp h) rfl
  intro L hb
  obtain ⟨kept, htG⟩ := H2 L hb
  refine ⟨fun x hx nm six hat => ?_, kept.added⟩
  rw [kept.ns] at hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hAl : A.length = rp.answers.val := by rw [← hLA, hA]
  have hjl : A.length + j < (A ++ L0.ns).length := by simp; omega
  have e : (A ++ L0.ns)[A.length + j]'hjl = L0.ns[j]'hj := by
    rw [List.getElem_append_right (by omega)]; simp
  have h1 : fr.val ≤ A.length + j := by omega
  have h2 : A.length + j < upto.val := by rw [hupv, ← hAl, ← hN]; omega
  by_cases hpk : PickOk .Glue (L0.ns[j]'hj) nm
  · have := htG (A.length + j) hjl h1 h2 nm six (by rw [e]; exact hat) (by rw [e]; exact hpk)
    rw [e] at this; exact this
  · have := kept.targets (A.length + j) hjl h1 h2 nm six (by rw [e]; exact hat) (by rw [e]; exact hpk)
    rw [e] at this; exact this

/-! ## The guards saying no: `same_as_row` false is no SameRR (RFC 2181 5) -/



/-! ## `add_once`: a zone row in the answer section once -/

open DnsResponderLookupExact in
/-- `same_as_row` saying no: the staged record and the zone row are not the
same RR (the converse of `DnsResponderLookupExact.same_as_row_true`). -/
theorem same_as_row_false (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {k : Nat}
    {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR} (hr : RowFlat (st.val.take k) r x)
    {row : responder.RecordRow} {y : Dns.RR}
    (hy : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.same_as_row MI s r row = ok false) : ¬ Dns.SameRR x y := by
  intro hsr
  have hp := DnsResponderStore.sameRRSet_iff.mp hsr.1
  have hsn := hp.owner; have hsc := hp.rclass; have hst' := hp.type; have hsd := hsr.2
  have htype := hr.type_eq; have hcls := hr.class_eq
  have hnend := hr.name_end; have hnat := hr.name_at; have hdend := hr.data_end
  have hdat := hr.data_at; have hdle := hr.data_le; have hxv := hr.name_valid; have hfits := hr.rdata_fits
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨sec, st0, _har⟩ := hg.sizes.arenas
  have hsec := _har.sections_ref; have hst0 := _har.stage_ref; have hroom := _har.stage_room; have hmax := _har.stage_max
  rw [hst, ok.injEq] at hst0; subst hst0
  have hlim := hg.sizes.octets
  have hoclen : (octetsOf MI s).length = oc.val.length := by rw [hov, wireOf_length]
  obtain ⟨hyt, hyc, -⟩ := rrOf_fields hy.rr
  obtain ⟨rest1, hrest1⟩ := drop_of_at hnat
  obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_same_name_rfc st oc _ _ x.name y.name _ _ hxv hy.owner.1
    hrest1 (drop_of_nameAt oc hov hy.owner)
  cases (DnsEffect.Responder.Resolve.same_as_row_effect MI s r row false).mp h with
  | differs differs =>
    rcases differs with hc | hc
    · apply hc; apply UScalar.eq_of_val_eq; rw [← htype, hst', hyt, fin16_val]
    · apply hc; apply UScalar.eq_of_val_eq; rw [← hcls, hsc, hyc, fin16_val]
  | otherOwner kind class_ view octets owner =>
    rw [hst, ok.injEq] at view; subst view
    rw [hoc, ok.injEq] at octets; subst octets
    rw [hcb, ok.injEq] at owner; subst owner
    exact absurd (hcv.mpr hsn) (by simp)
  | @data st1 o i b kind class_ view octets owner len same =>
    rw [hst, ok.injEq] at view; subst view
    rw [hoc, ok.injEq] at octets; subst octets
    have hiv : i.val = r.data.end.val - r.data.start.val := by
      rw [DnsEffect.Codec.span_len_eq, ok.injEq] at len
      rw [← len, DnsEffect.Codec.spanLen_val]
    have hfy := (rowOk_rrFits hy hlim).1
    obtain ⟨-, -, hfy, -⟩ := hfy
    rw [hyt, hyc, fin16_val, fin16_val] at hfy
    have hfx : Dns.Wire.RData.Fits (Dns.rdataFormat row.kind.val row.class.val) x.rdata := by
      rw [← kind, ← class_, ← htype, ← hcls]; exact hfits
    have hylen : row.data_len.val = (Dns.flatRData y.rdata).length := DnsResponderStore.rowOk_dataLength hy hlim
    have hPl : (st.val.take k).length ≤ st.length := by simp [Slice.length]
    have hax : Dns.Wire.At (wireOf st.val) r.data.start.val (Dns.flatRData x.rdata) :=
      at_prefix (List.take_prefix _ _) hdat
    have hay : Dns.Wire.At (wireOf oc.val) row.data.val (Dns.flatRData y.rdata) := by
      rw [← hov]; exact at_of_slice hy.flat
    exact same_data_false row.kind row.class.val st oc r.data.start i row.data row.data_len
      x.rdata y.rdata hfx hfy hax (by rw [hiv, hdend]; omega) hay hylen
      (by
        rw [hiv]
        have h1 := hdle
        have h2 : (st.val.take k).length ≤ st.val.length := by simp
        have h3 : st.length = st.val.length := rfl
        omega)
      (by have := hy.data; omega) hsd same

/-- `record_in_reply` false for zone row `row` (RR `y`): no glue or other
address RR of the reply is the same RR as `y`. -/
theorem record_in_reply_false (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.record_in_reply MI s rp row = ok false) :
    ∀ x ∈ L.gl ++ L.ex, ¬ Dns.SameRR x y := by
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
  cases (DnsEffect.Responder.Resolve.record_in_reply_effect MI s rp row false).mp h with
  | @mk start en b start_ stop_ walk =>
    have hoptv : DnsEffect.Responder.Resolve.optRow rp = optN rp := rfl
    rw [hoptv] at start_
    have H : ∀ (n : Usize) b, DnsEffect.Responder.Resolve.RecordInReply.Walk MI s row en n b → b = false →
        start.val ≤ n.val → ∀ j, n.val ≤ j → j < en.val → ∀ hj : j < rows.val.length,
          responder.resolve.Server.same_as_row MI s (rows.val[j]'hj) row = ok false := by
      intro n b w
      induction w with
      | done past => intro _ _ j hj1 hj2 hj; omega
      | found lt read same => exact fun h => by cases h
      | @next n n1 r0 b lt read same step rest ih =>
        intro hb hsn j hj1 hj2 hj
        by_cases hjn : j = n.val
        · subst hjn
          have hnr : n.val < rows.length := by omega
          rw [row_spec MI s rows hrows n hnr, ok.injEq] at read
          subst read
          exact same
        · exact ih hb (by omega) j (by omega) hj2 hj
    intro x hx hsr
    have hlr : en.val ≤ rows.val.length := by
      have : rows.length = rows.val.length := rfl
      omega
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
      have hjl : start.val + q < rows.val.length := by omega
      obtain ⟨hk, hf⟩ := forall₂_slice fG (start.val + q) (by omega) (by omega) hjl
      have e : L.gl[start.val + q - (rp.answers.val + rp.authorities.val + optN rp)]'hk = L.gl[q]'hq := by
        simp only [show start.val + q - (rp.answers.val + rp.authorities.val + optN rp) = q by omega]
      rw [e] at hf
      exact same_as_row_false MI hlaw hg hst hf hrow
        (H start _ walk rfl le_rfl (start.val + q) (by omega) (by omega) hjl) hsr
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
      have hjl : start.val + rp.glue.val + q < rows.val.length := by omega
      obtain ⟨hk, hf⟩ := forall₂_slice fE (start.val + rp.glue.val + q) (by omega) (by omega) hjl
      have e : L.ex[start.val + rp.glue.val + q -
          (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val)]'hk = L.ex[q]'hq := by
        simp only [show start.val + rp.glue.val + q -
          (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val) = q by omega]
      rw [e] at hf
      exact same_as_row_false MI hlaw hg hst hf hrow
        (H start _ walk rfl le_rfl (start.val + rp.glue.val + q) (by omega) (by omega) hjl) hsr

end DnsResponderLookupSets
