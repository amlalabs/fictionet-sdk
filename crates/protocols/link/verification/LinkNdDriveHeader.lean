import LinkNdDrive
import LinkNdModel
import LinkNdChecksum
import LinkWire.Constants

/-! # The fixed part of a received ND message, as a caller drives it

From the state `Message::receiving` starts in (`init`), the first octets
of a message, fed as `LinkNdDrive.received` feeds them, either end in a
refusal, when RFC 4861's checks on the fixed part fail (the type is not an
ND type, the message is shorter than its fixed part, the Code is not 0, or
an address or receiver check of sections 6.1, 7.1 and 8.1 fails), or give
exactly one event, the header, whose body is what `Link.Nd.bodyOf` reads
(`header_phase`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning

namespace LinkNdDriveHeader

/-! ## The octets the fixed part reads -/

theorem byteAt_take (b : Link.Bytes) (n i : Nat) (h : i < n) :
    Link.byteAt (b.take n) i = Link.byteAt b i := by
  simp [Link.byteAt, List.getD_eq_getElem?_getD, h]

theorem be16At_take (b : Link.Bytes) (n i : Nat) (h : i + 2 ≤ n) :
    Link.be16At (b.take n) i = Link.be16At b i := by
  simp only [Link.be16At, byteAt_take b n i (by omega), byteAt_take b n (i + 1) (by omega)]

theorem be32At_take (b : Link.Bytes) (n i : Nat) (h : i + 4 ≤ n) :
    Link.be32At (b.take n) i = Link.be32At b i := by
  simp only [Link.be32At, byteAt_take b n i (by omega), byteAt_take b n (i + 1) (by omega),
    byteAt_take b n (i + 2) (by omega), byteAt_take b n (i + 3) (by omega)]

theorem ip6At_take (b : Link.Bytes) (n i : Nat) (h : i + 16 ≤ n) :
    Link.Nd.ip6At (b.take n) i = Link.Nd.ip6At b i := by
  apply Vector.ext
  intro j hj
  simp only [Link.Nd.ip6At, Vector.getElem_ofFn]
  simp [List.getD_eq_getElem?_getD, show i + j < n by omega]

/-- The fixed part reads only its own octets. -/
theorem bodyOf_take (k : Link.Nd.Kind) (b : Link.Bytes) (n : Nat) (h : k.fixedLen ≤ n) :
    Link.Nd.bodyOf k (b.take n) = Link.Nd.bodyOf k b := by
  cases k with
  | routerSolicitation => rfl
  | routerAdvertisement =>
    simp only [Link.Nd.Kind.fixedLen] at h
    simp only [Link.Nd.bodyOf, byteAt_take b n 4 (by omega), byteAt_take b n 5 (by omega),
      be16At_take b n 6 (by omega), be32At_take b n 8 (by omega), be32At_take b n 12 (by omega)]
  | neighborSolicitation =>
    simp only [Link.Nd.Kind.fixedLen] at h
    simp only [Link.Nd.bodyOf, ip6At_take b n 8 (by omega)]
  | neighborAdvertisement =>
    simp only [Link.Nd.Kind.fixedLen] at h
    simp only [Link.Nd.bodyOf, byteAt_take b n 4 (by omega), ip6At_take b n 8 (by omega)]
  | redirect =>
    simp only [Link.Nd.Kind.fixedLen] at h
    simp only [Link.Nd.bodyOf, ip6At_take b n 8 (by omega), ip6At_take b n 24 (by omega)]

/-- The kind of a header is the kind whose body it views. -/
theorem kind_of_view (H : ndp.Header) (k : Link.Nd.Kind) (b : Link.Bytes)
    (h : LinkNdValidate.bodyView H = Link.Nd.bodyOf k b) : LinkNdOptions.headerKind H = k := by
  cases H <;> cases k <;> simp_all [LinkNdValidate.bodyView, Link.Nd.bodyOf, LinkNdOptions.headerKind]

/-- The fixed header's size is the kind's fixed length, or 0 for a type
that is not an ND type. -/
theorem size_kind (b : U8) : ∃ sz : Usize, ndp.fixed.size b = ok sz ∧
    (match Link.Nd.kindOf b.val with
      | none => sz.val = 0
      | some k => sz.val = k.fixedLen) := by
  have hv : b.val < 256 := by scalar_tac
  by_cases h3 : b.val = 133
  · have e : b = 133#u8 := UScalar.eq_of_val_eq (by simpa using h3)
    subst e
    exact ⟨8#usize, by unfold ndp.fixed.size; rfl, by simp [Link.Nd.kindOf, Link.Nd.Kind.fixedLen]⟩
  by_cases h4 : b.val = 134
  · have e : b = 134#u8 := UScalar.eq_of_val_eq (by simpa using h4)
    subst e
    exact ⟨16#usize, by unfold ndp.fixed.size; rfl, by simp [Link.Nd.kindOf, Link.Nd.Kind.fixedLen]⟩
  by_cases h5 : b.val = 135
  · have e : b = 135#u8 := UScalar.eq_of_val_eq (by simpa using h5)
    subst e
    exact ⟨24#usize, by unfold ndp.fixed.size; rfl, by simp [Link.Nd.kindOf, Link.Nd.Kind.fixedLen]⟩
  by_cases h6 : b.val = 136
  · have e : b = 136#u8 := UScalar.eq_of_val_eq (by simpa using h6)
    subst e
    exact ⟨24#usize, by unfold ndp.fixed.size; rfl, by simp [Link.Nd.kindOf, Link.Nd.Kind.fixedLen]⟩
  by_cases h7 : b.val = 137
  · have e : b = 137#u8 := UScalar.eq_of_val_eq (by simpa using h7)
    subst e
    exact ⟨40#usize, by unfold ndp.fixed.size; rw [LinkNdFixed.fixed_max]; rfl,
      by simp [Link.Nd.kindOf, Link.Nd.Kind.fixedLen]⟩
  have hk : Link.Nd.kindOf b.val = none := by
    unfold Link.Nd.kindOf
    split <;> simp_all
  refine ⟨0#usize, ?_, by simp [hk]⟩
  unfold ndp.fixed.size
  split
  any_goals rfl
  all_goals exfalso
  all_goals first | exact h3 rfl | exact h4 rfl | exact h5 rfl | exact h6 rfl | exact h7 rfl

/-- The whole fixed part of a message of kind `k`, octet by octet from
`Start`: refused with `Code` when the Code is not 0, else a header whose
body is the one `Link.Nd.bodyOf` reads. -/
theorem header_semantic (hd : List U8) (k : Link.Nd.Kind) (b0 : U8) (tail : List U8)
    (heq : hd = b0 :: tail) (hk : Link.Nd.kindOf b0.val = some k) (hlen : hd.length = k.fixedLen) :
    ∃ H f, LinkNdFixed.fixedRun .Start hd =
        ok (if Link.byteAt (hd.map Link.ofWire) 1 = 0 then .Ok (some H) else .Err .Code, f) ∧
      Link.Nd.bodyOf k (hd.map Link.ofWire) = LinkNdValidate.bodyView H := by
  have hmax : hd.length ≤ Usize.max := by
    have : k.fixedLen ≤ 40 := by cases k <;> simp [Link.Nd.Kind.fixedLen]
    have : (40 : Nat) ≤ Usize.max := by scalar_tac
    omega
  let s : Slice U8 := Slice.from hd hmax
  have hs : s.val = hd := Slice.from_val _ _
  subst heq
  have hv : b0.val < 256 := by scalar_tac
  unfold Link.Nd.kindOf at hk
  split at hk <;> simp only [Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;>
    rename_i hb <;> simp only [Link.Nd.Kind.fixedLen, List.length_cons] at hlen
  · have e : b0 = (133#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [hb]; rfl)
    obtain ⟨f, hf, hbody⟩ := LinkNdFixed.solicitation_semantic s tail (by rw [hs, e]) (by omega)
    rw [hs] at hf hbody
    exact ⟨_, f, hf, hbody⟩
  · have e : b0 = (134#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [hb]; rfl)
    obtain ⟨f, hf, hbody⟩ := LinkNdFixed.advertisement_semantic s tail (by rw [hs, e]) (by omega)
    rw [hs] at hf hbody
    exact ⟨_, f, hf, hbody⟩
  · have e : b0 = (135#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [hb]; rfl)
    obtain ⟨f, hf, hbody⟩ := LinkNdFixed.neighbor_ns_semantic s tail (by rw [hs, e]) (by omega)
    rw [hs] at hf hbody
    exact ⟨_, f, hf, hbody⟩
  · have e : b0 = (136#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [hb]; rfl)
    obtain ⟨f, hf, hbody⟩ := LinkNdFixed.neighbor_na_semantic s tail (by rw [hs, e]) (by omega)
    rw [hs] at hf hbody
    exact ⟨_, f, hf, hbody⟩
  · have e : b0 = (137#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [hb]; rfl)
    obtain ⟨f, hf, hbody⟩ := LinkNdFixed.redirect_semantic s tail (by rw [hs, e]) (by omega)
    rw [hs] at hf hbody
    exact ⟨_, f, hf, hbody⟩

theorem byte_of_run (f : ndp.fixed.Fixed) (b : U8)
    (p : core.result.Result (Option ndp.Header) ndp.Error × ndp.fixed.Fixed)
    (h : LinkNdFixed.fixedRun f [b] = ok p) : ndp.fixed.Fixed.byte f b = ok p := by
  simp only [LinkNdFixed.fixedRun] at h
  cases hb : ndp.fixed.Fixed.byte f b with
  | ret q =>
    obtain ⟨r, n⟩ := q
    rw [hb, bind_ok] at h
    rcases r with (_ | _) | _ <;> simp_all
  | vis e k => rw [hb] at h; simp at h
  | div => rw [hb] at h; simp at h

theorem fixedRun_append (s f0 : ndp.fixed.Fixed) (pre l : List U8)
    (h : LinkNdFixed.fixedRun s pre = ok (.Ok none, f0)) :
    LinkNdFixed.fixedRun s (pre ++ l) = LinkNdFixed.fixedRun f0 l := by
  induction pre generalizing s with
  | nil =>
    simp only [LinkNdFixed.fixedRun, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  | cons c pre ih =>
    simp only [LinkNdFixed.fixedRun] at h
    simp only [List.cons_append, LinkNdFixed.fixedRun]
    cases hc : ndp.fixed.Fixed.byte s c with
    | ret p =>
      obtain ⟨r0, n0⟩ := p
      rw [hc] at h
      simp only [bind_ok] at h ⊢
      rcases r0 with (_ | _) | _
      · exact ih n0 h
      · simp at h
      · simp at h
    | vis e k => rw [hc] at h; simp at h
    | div => rw [hc] at h; simp at h

/-- The octets of a fixed part before its last leave it open. -/
theorem open_prefix (b0 : U8) (tail : List U8) (sz : Usize) (hs : ndp.fixed.size b0 = ok sz)
    (hz : sz.val ≠ 0) (hlt : tail.length + 1 < sz.val) :
    ∃ f0, LinkNdFixed.fixedRun .Start (b0 :: tail) = ok (.Ok none, f0) := by
  obtain ⟨_, _, h8, h40⟩ : ∃ x : Nat, x = 0 ∧ 8 ≤ sz.val ∧ sz.val ≤ 40 := by
    obtain ⟨sz', hs', hb⟩ := LinkNdFixed.size_spec b0
    rw [hs] at hs'
    simp only [ok.injEq] at hs'
    subst hs'
    exact ⟨0, rfl, by omega, by omega⟩
  have hstart := LinkNdFixed.start_byte b0 sz hs
  simp only [hz, ↓reduceIte] at hstart
  obtain ⟨a1, arr1, -, -, -, hrun⟩ := LinkNdFixed.gather_run b0 sz hs h40 tail 1#usize
    ((Std.Array.repeat 40#usize 0#u8).set 0#usize b0) (by simp) (by simp) (by simp; omega)
  exact ⟨_, by simp only [LinkNdFixed.fixedRun, hstart, bind_ok]; exact hrun⟩

/-! ## The starting state -/

section

variable {R : Type} (inst : ndp.ReceiverView R)

/-- The state `Message::receiving` starts in. -/
def init (env : ndp.Envelope) (rcv : R) (sum : checksum.Internet) : ndp.Message R :=
  { envelope := env, receiver := some rcv, sum, total := 0#usize,
    header := .RouterSolicitation, fixed := .Start, header_done := false,
    option := .Mtu 0#u32, option_have := 0#usize, option_size := 0#usize,
    option_start := 0#usize, option_fields := .Ignore, out := none, done := false,
    ended := false, sending := false }

/-- `Message::receiving` refuses a hop limit other than 255 (RFC 4861
sections 6.1 and 7.1) and otherwise starts with the checksum of the
pseudo-header. -/
theorem receiving_spec (env : ndp.Envelope) (rcv : R) :
    ∃ sum, Holds sum (LinkNdChecksum.pseudoStart env) ∧
      ndp.Message.receiving inst env rcv =
        ok (if env.hop_limit.val = 255 then .Ok (init env rcv sum) else .Err .HopLimit) := by
  obtain ⟨sum, hsum, hholds⟩ := LinkNdChecksum.checksum_spec env
  refine ⟨sum, hholds, ?_⟩
  unfold ndp.Message.receiving ndp.Message.with_receiver
  by_cases h : env.hop_limit.val = 255
  · have e : env.hop_limit = ndp.HOP_LIMIT := by
      rw [LinkWire.hop_limit_eq]; exact UScalar.eq_of_val_eq (by simpa using h)
    simp only [h, ↓reduceIte]
    simp only [e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hsum, bind_ok, init]
  · have e : env.hop_limit ≠ ndp.HOP_LIMIT := by
      unfold ndp.HOP_LIMIT; intro he; apply h; rw [he]; rfl
    simp [e, h]

/-- A refusal at an octet ends the whole message with a refusal. -/
theorem refused_rest (pre : List U8) (b : U8) (rest : List U8) (evs : List ndp.Event)
    (s0 s t : ndp.Message R) (e : ndp.Error)
    (hpre : pre.foldl (LinkNdDrive.step inst) (ok (.ok ([], s0))) = ok (.ok (evs, s)))
    (hb : LinkNdRun.mbyte inst s b = ok t) (hout : t.out = some (.Err e)) :
    (do let a ← (pre ++ b :: rest).foldl (LinkNdDrive.step inst) (ok (.ok ([], s0)))
        LinkNdDrive.close inst a) = ok (.error e) := by
  rw [LinkNdDrive.fold_append, hpre, List.foldl_cons,
    LinkNdDrive.step_refuse inst evs s t b e hb hout, LinkNdDrive.fold_error, bind_ok]
  rfl

/-! ## The fixed part -/

/-- The checks of RFC 4861 on the fixed part of a message of kind `k`, as
`LinkNdModel.ndModel` makes them after the hop limit. -/
def Passes (rx : Link.Nd.Receiver) (ip : Link.Nd.IpFields) (D : Link.Bytes) (k : Link.Nd.Kind) :
    Prop :=
  Link.Nd.kindOf (Link.byteAt D 0) = some k ∧ k.fixedLen ≤ D.length ∧ Link.byteAt D 1 = 0 ∧
    LinkNdHeaderFacts.allowed rx ip.src (Link.Nd.bodyOf k D) = true ∧
    LinkNdAddressFacts.AddressValid (Link.Nd.bodyOf k D) ip.src ip.dst

/-- What the state after a fixed part holds. -/
structure After (env : ndp.Envelope) (rcv : R) (icmp : List U8) (k : Link.Nd.Kind)
    (H : ndp.Header) (s : ndp.Message R) : Prop where
  envelope : s.envelope = env
  receiver : s.receiver = some rcv
  sending : s.sending = false
  done : s.done = false
  out : s.out = none
  header_done : s.header_done = true
  have0 : s.option_have = 0#usize
  header : s.header = H
  total : s.total.val = k.fixedLen
  sum : Holds s.sum (LinkNdChecksum.pseudoStart env ++ icmp.take k.fixedLen)

/-- `check_header` passes exactly when the address checks of RFC 4861
sections 6.1, 7.1 and 8.1 and the receiver's checks pass. -/
theorem checkResult_ok (rx : Link.Nd.Receiver) (s : ndp.Message R) (rcv : R)
    (hr : s.receiver = some rcv) (H : ndp.Header) :
    LinkNdHeader.checkResult rx s H = .Ok () ↔
      LinkNdAddressFacts.AddressValid (LinkNdValidate.bodyView H)
          (LinkWire.ip6 s.envelope.source.val) (LinkWire.ip6 s.envelope.destination.val) ∧
        LinkNdHeaderFacts.allowed rx (LinkWire.ip6 s.envelope.source.val)
          (LinkNdValidate.bodyView H) = true := by
  have hv := LinkNdValidate.validate_header_accepts H s.envelope
  rw [LinkNdValidate.validate_header_total] at hv
  unfold LinkNdHeader.checkResult
  cases ha : LinkNdValidate.addressResult H s.envelope with
  | Err e =>
    rw [ha] at hv
    simp only [reduceCtorEq, false_iff, not_and]
    intro hA
    exact absurd (hv.mpr hA) (by simp)
  | Ok u =>
    rw [ha] at hv
    have hA := hv.mp rfl
    simp only [hr]
    split_ifs with hal <;> simp [hA, hal]

theorem getD_take_val (l : List U8) (n i : Nat) (h : i < n) :
    Link.byteAt ((l.take n).map Link.ofWire) i = Link.byteAt (l.map Link.ofWire) i := by
  rw [List.map_take]; exact byteAt_take _ n i h

/-- The fixed part, as a caller feeds it from the start: a refusal, when
RFC 4861's checks on the fixed part fail, or the header event alone, whose
body is the one `Link.Nd.bodyOf` reads. -/
theorem header_phase (rx : Link.Nd.Receiver) (rcv : R)
    (hcalls : LinkNdHeader.ReceiverCalls inst rcv rx) (env : ndp.Envelope)
    (ip : Link.Nd.IpFields) (hsrc : ip.src = LinkWire.ip6 env.source.val)
    (hdst : ip.dst = LinkWire.ip6 env.destination.val) (sum0 : checksum.Internet)
    (hsum : Holds sum0 (LinkNdChecksum.pseudoStart env)) (icmp : List U8)
    (hlen : icmp.length ≤ LinkNdRun.MAX) :
    ((¬ ∃ k, Passes rx ip (icmp.map Link.ofWire) k) ∧
      ∃ e, (do let a ← icmp.foldl (LinkNdDrive.step inst) (ok (.ok ([], init env rcv sum0)))
               LinkNdDrive.close inst a) = ok (.error e)) ∨
    ∃ k H s1, Passes rx ip (icmp.map Link.ofWire) k ∧
      LinkNdValidate.bodyView H = Link.Nd.bodyOf k (icmp.map Link.ofWire) ∧
      (icmp.take k.fixedLen).foldl (LinkNdDrive.step inst) (ok (.ok ([], init env rcv sum0))) =
        ok (.ok ([.Header H], s1)) ∧ After env rcv icmp k H s1 := by
  have hrx : ∀ v, (init env rcv sum0).receiver = some v → LinkNdHeader.ReceiverCalls inst v rx := by
    intro v hv
    simp only [init, Option.some.injEq] at hv
    exact hv ▸ hcalls
  match icmp, hlen with
  | [], _ =>
    left
    refine ⟨?_, .Cut, ?_⟩
    · rintro ⟨k, hk, -⟩
      simp [Link.byteAt, Link.Nd.kindOf] at hk
    · simp only [List.foldl_nil, bind_ok]
      exact LinkNdDrive.close_cut inst [] _ rfl (Or.inl rfl)
  | b0 :: tail, hlen =>
  have hl1 : tail.length + 1 ≤ LinkNdRun.MAX := by simpa using hlen
  have hb0 : Link.byteAt ((b0 :: tail).map Link.ofWire) 0 = b0.val := by
    rw [LinkWire.byteAt_map]; rfl
  obtain ⟨sz, hs, hk⟩ := size_kind b0
  rcases hko : Link.Nd.kindOf b0.val with _ | k
  · -- not an ND type: refused at the first octet
    rw [hko] at hk
    simp only at hk
    left
    refine ⟨?_, .Type, ?_⟩
    · rintro ⟨k, hk', -⟩
      rw [hb0, hko] at hk'
      cases hk'
    have hstart := LinkNdFixed.start_byte b0 sz hs
    simp only [hk, ↓reduceIte] at hstart
    obtain ⟨t, -, hb⟩ := LinkNdRun.byte_header inst (init env rcv sum0) b0 rx hrx rfl rfl rfl
      (by simp [init]) (.Err .Type) .Start hstart
    simp only [LinkNdHeader.headerResult] at hb
    exact LinkNdDriveHeader.refused_rest inst [] b0 tail [] (init env rcv sum0) _ _ .Type rfl hb rfl
  rw [hko] at hk
  simp only at hk
  have hk8 : 8 ≤ k.fixedLen ∧ k.fixedLen ≤ 40 := by
    cases k <;> simp [Link.Nd.Kind.fixedLen]
  by_cases hshort : (b0 :: tail).length < k.fixedLen
  · -- shorter than its fixed part: the end finds the header unfinished
    left
    refine ⟨?_, .Cut, ?_⟩
    · rintro ⟨k', hk', hfull, -⟩
      rw [hb0, hko] at hk'
      cases hk'
      simp at hfull hshort
      omega
    have hsh : tail.length + 1 < k.fixedLen := by simpa using hshort
    obtain ⟨f0, hrun⟩ := open_prefix b0 tail sz hs (by omega) (by omega)
    obtain ⟨t, -, hfeed⟩ := LinkNdRun.feed_open inst rx (init env rcv sum0) (b0 :: tail) f0 hrx
      rfl rfl rfl (by simp [init]; omega) hrun
    rw [LinkNdDrive.fold_feed inst _ [] _ _ hfeed rfl rfl, bind_ok]
    exact LinkNdDrive.close_cut inst [] _ rfl (Or.inl rfl)
  -- the whole fixed part is there
  have hfull : k.fixedLen ≤ (b0 :: tail).length := by omega
  set n := k.fixedLen with hn
  set icmp := b0 :: tail with hicmp
  set hd := icmp.take n with hhd
  have hdlen : hd.length = n := by simp [hhd]; omega
  have hhd0 : hd = b0 :: tail.take (n - 1) := by
    simp only [hhd, hicmp]
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hm]; simp
  obtain ⟨H, f, hrunH, hbodyH⟩ := header_semantic hd k b0 (tail.take (n - 1)) hhd0 hko hdlen
  set pre := hd.take (n - 1) with hpre
  set last := hd.getD (n - 1) 0#u8 with hlast
  have hsplit : hd = pre ++ [last] := by
    have := LinkNdFixed.take_snoc hd (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, List.take_of_length_le (by omega)] at this
    exact this
  have hpre0 : pre = b0 :: tail.take (n - 2) := by
    rw [hpre, hhd0]
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
    rw [hm]
    simp only [List.take_succ_cons, List.take_take, List.cons.injEq, true_and]
    congr 1
    omega
  have hprelen : pre.length = n - 1 := by
    rw [hpre0]; simp only [List.length_cons, List.length_take]
    have : n ≤ tail.length + 1 := by simpa [hicmp] using hfull
    omega
  obtain ⟨f0, hrun0⟩ := open_prefix b0 (tail.take (n - 2)) sz hs (by omega)
    (by simp only [List.length_take, hk]; omega)
  rw [← hpre0] at hrun0
  have hlastb : ndp.fixed.Fixed.byte f0 last = ok (if Link.byteAt (hd.map Link.ofWire) 1 = 0
      then .Ok (some H) else .Err .Code, f) := by
    apply byte_of_run
    rw [← fixedRun_append .Start f0 pre [last] hrun0, ← hsplit]
    exact hrunH
  obtain ⟨t0, ht0, hfeed⟩ := LinkNdRun.feed_open inst rx (init env rcv sum0) pre f0 hrx
    rfl rfl rfl (by simp [init]; omega) hrun0
  obtain ⟨s1, hs1⟩ : ∃ s1 : ndp.Message R, s1 = { (init env rcv sum0) with
      sum := pre.foldl ibyte sum0, total := t0, fixed := f0 } := ⟨_, rfl⟩
  have hfeed' : LinkNdRun.feed inst (init env rcv sum0) pre = ok s1 := by rw [hfeed, hs1]; rfl
  have hfold0 := LinkNdDrive.fold_feed inst pre [] _ _ hfeed' (by rw [hs1]; rfl) (by rw [hs1]; rfl)
  have hrx1 : ∀ v, s1.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx := by
    rw [hs1]; exact hrx
  obtain ⟨t, ht, hbyte⟩ := LinkNdRun.byte_header inst s1 last rx hrx1 (by rw [hs1]; rfl)
    (by rw [hs1]; rfl) (by rw [hs1]; rfl) (by rw [hs1]; simp [init] at ht0 ⊢; omega) _ f (by rw [hs1]; exact hlastb)
  have hrest : icmp = pre ++ last :: icmp.drop n := by
    rw [← List.singleton_append, ← List.append_assoc, ← hsplit, hhd, List.take_append_drop]
  have hD1 : Link.byteAt (icmp.map Link.ofWire) 1 = Link.byteAt (hd.map Link.ofWire) 1 :=
    (getD_take_val icmp n 1 (by omega)).symm
  have hbodyD : Link.Nd.bodyOf k (icmp.map Link.ofWire) = LinkNdValidate.bodyView H := by
    rw [← bodyOf_take k _ n (le_refl _), ← List.map_take]
    exact hbodyH
  have hkD : Link.Nd.kindOf (Link.byteAt (icmp.map Link.ofWire) 0) = some k := by
    rw [hb0, hko]
  by_cases hcode : Link.byteAt (hd.map Link.ofWire) 1 = 0
  swap
  · -- Code is not 0
    left
    refine ⟨?_, .Code, ?_⟩
    · rintro ⟨k', hk', -, hc, -⟩
      exact hcode (hD1 ▸ hc)
    simp only [hcode, ↓reduceIte, LinkNdHeader.headerResult] at hbyte
    rw [hrest]
    exact refused_rest inst pre last _ [] _ s1 _ .Code hfold0 hbyte rfl
  simp only [hcode, ↓reduceIte, LinkNdHeader.headerResult] at hbyte
  have hcounted_env : (LinkNdRun.counted s1 last t).envelope = env := by rw [hs1]; rfl
  have hcheck := checkResult_ok rx (LinkNdRun.counted s1 last t) rcv (by rw [hs1]; rfl) H
  rw [hcounted_env, ← hsrc, ← hdst] at hcheck
  cases hc : LinkNdHeader.checkResult rx (LinkNdRun.counted s1 last t) H with
  | Err e =>
    left
    rw [hc] at hcheck hbyte
    simp only at hbyte
    refine ⟨?_, e, ?_⟩
    · rintro ⟨k', hk', -, -, hal, hav⟩
      rw [hkD] at hk'
      cases hk'
      rw [hbodyD] at hal hav
      exact absurd (hcheck.mpr ⟨hav, hal⟩) (by simp)
    rw [hrest]
    exact refused_rest inst pre last _ [] _ s1 _ e hfold0 hbyte rfl
  | Ok u =>
    right
    rw [hc] at hcheck hbyte
    simp only at hbyte
    obtain ⟨hav, hal⟩ := hcheck.mp rfl
    refine ⟨k, H, { (LinkNdHeader.accept (LinkNdRun.counted s1 last t) H) with out := none },
      ⟨hkD, by simpa using hfull, hD1 ▸ hcode, hbodyD ▸ hal, hbodyD ▸ hav⟩, hbodyD.symm, ?_, ?_⟩
    · rw [← hhd, hsplit, LinkNdDrive.fold_append, hfold0, List.foldl_cons, List.foldl_nil]
      exact LinkNdDrive.step_more inst [] s1 _ last _ hbyte rfl
    · subst hs1
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · simp only [LinkNdHeader.accept, LinkNdRun.counted]
        simp [init] at ht0 ht
        omega
      · simp only [LinkNdHeader.accept, LinkNdRun.counted]
        have := holds_foldl (pre ++ [last]) sum0 _ hsum
        rw [List.foldl_append] at this
        rw [← hhd, hsplit]
        simpa using this

end

end LinkNdDriveHeader
