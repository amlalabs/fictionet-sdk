import SshRefines.Names

/-! # Algorithm negotiation (RFC 4253 section 7.1)

`contains_spec`: whether a name list holds a name. `choose_spec` and
`chosen_spec`: the client's first admitted name that the server also lists,
as `Ssh.chooseFirst` of the admitted client names. `kex_of_spec` and
`is_signing_key_spec`: the two admission tests (`Ssh.dhGroupOf`,
`Ssh.signingKeyAlgs`). `negotiate_spec`: `engine.negotiate` is
`SshSpec.negotiate` of the views, both ways. `wrong_guess_spec`: the guess
test of a negotiated exchange is `SshSpec.wrongGuess`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open View

variable {B N M A W : Type}

section
variable {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
  {m : Model B N M A} {c : SshSpec.Config} {w : W}

/-- The bytes of a handle, read through `as_ref`. -/
theorem as_ref_bytes (laws : Laws bi wi ai m c w) (b : B) :
    ∃ sl, bi.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok sl ∧ sliceBytes sl = m.bytes b :=
  laws.asRef b

theorem contains_loop_spec (laws : Laws bi wi ai m c w) (list : Slice B) (label : Slice Std.U8) :
    ∀ (k : Nat) (pos : Usize), list.val.length - pos.val = k → pos.val ≤ list.val.length →
      engine.contains_loop bi.coreconvertAsRefSelfSliceU8Inst list label pos =
        ok (((list.val.drop pos.val).map m.bytes).contains (sliceBytes label)) := by
  intro k
  induction k with
  | zero =>
    intro pos hk hp
    have stop : ¬ pos < Slice.len list := by
      have : (Slice.len list).val = list.val.length := Slice.len_val list
      scalar_tac
    rw [engine.contains_loop, List.drop_eq_nil_of_le (by omega)]
    simp only [stop, ↓reduceIte]
    rfl
  | succ k ih =>
    intro pos hk hp
    have hpx : pos.val < list.val.length := by omega
    have go : pos < Slice.len list := by
      have : (Slice.len list).val = list.val.length := Slice.len_val list
      scalar_tac
    have vcap := list.property
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    obtain ⟨sl, hsl, hslv⟩ := as_ref_bytes laws list.val[pos.val]
    have idx : Slice.index_usize list pos = ok list.val[pos.val] := by
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec list pos (by scalar_tac))
      rw [hx]
      congr 1
    have split : list.val.drop pos.val = list.val[pos.val] :: list.val.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    rw [engine.contains_loop, split]
    simp only [go, ↓reduceIte, idx, bind_ok, hsl, slice_eq_spec, List.map_cons,
      List.contains_cons]
    rw [hslv]
    by_cases same : m.bytes list.val[pos.val] = sliceBytes label
    · rw [decide_eq_true same, same, beq_iff_eq.mpr rfl, Bool.true_or]
      rfl
    · have ne : (sliceBytes label == m.bytes list.val[pos.val]) = false :=
        beq_eq_false_iff_ne.mpr fun h => same h.symm
      rw [decide_eq_false same]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hp1, bind_ok, ih p1 (by omega) (by omega), hp1v, ne, Bool.false_or]

/-- Whether a name list holds a name. -/
theorem contains_spec (laws : Laws bi wi ai m c w) (list : Slice B) (label : Slice Std.U8) :
    engine.contains bi.coreconvertAsRefSelfSliceU8Inst list label =
      ok ((list.val.map m.bytes).contains (sliceBytes label)) := by
  unfold engine.contains
  rw [contains_loop_spec laws list label _ 0#usize rfl (by simp)]
  rfl

end

theorem dss_bytes : sliceBytes names.SSH_DSS.to_slice = SshSpec.«name» "ssh-dss" := by
  unfold names.SSH_DSS; decide

theorem rsa_bytes : sliceBytes names.SSH_RSA.to_slice = SshSpec.«name» "ssh-rsa" := by
  unfold names.SSH_RSA; decide

theorem pgp_rsa_bytes : sliceBytes names.PGP_SIGN_RSA.to_slice = SshSpec.«name» "pgp-sign-rsa" := by
  unfold names.PGP_SIGN_RSA; decide

theorem pgp_dss_bytes : sliceBytes names.PGP_SIGN_DSS.to_slice = SshSpec.«name» "pgp-sign-dss" := by
  unfold names.PGP_SIGN_DSS; decide

theorem rsa_sha2_256_bytes :
    sliceBytes names.RSA_SHA2_256.to_slice = SshSpec.«name» "rsa-sha2-256" := by
  unfold names.RSA_SHA2_256; decide

theorem rsa_sha2_512_bytes :
    sliceBytes names.RSA_SHA2_512.to_slice = SshSpec.«name» "rsa-sha2-512" := by
  unfold names.RSA_SHA2_512; decide

theorem ed25519_bytes : sliceBytes names.SSH_ED25519.to_slice = SshSpec.«name» "ssh-ed25519" := by
  unfold names.SSH_ED25519; decide

theorem group1_name : sliceBytes names.GROUP1.to_slice = SshSpec.«name» "diffie-hellman-group1-sha1" := by
  unfold names.GROUP1; decide

theorem group14_name :
    sliceBytes names.GROUP14.to_slice = SshSpec.«name» "diffie-hellman-group14-sha1" := by
  unfold names.GROUP14; decide

theorem group14_sha256_name :
    sliceBytes names.GROUP14_SHA256.to_slice = SshSpec.«name» "diffie-hellman-group14-sha256" := by
  unfold names.GROUP14_SHA256; decide

/-- RFC 4253 section 6.6, RFC 8332 section 3, RFC 8709: the seven host key algorithms whose
formats the protocol spec states (`Ssh.signingKeyAlgs`). -/
theorem is_signing_key_spec (sl : Slice Std.U8) :
    names.is_signing_key sl = ok (decide (sliceBytes sl ∈ Ssh.signingKeyAlgs)) := by
  simp only [names.is_signing_key, index_full, bind_ok, slice_eq_spec, dss_bytes, rsa_bytes,
    pgp_rsa_bytes, pgp_dss_bytes, rsa_sha2_256_bytes, rsa_sha2_512_bytes, ed25519_bytes]
  by_cases h1 : sliceBytes sl = SshSpec.«name» "ssh-dss"
  · simp [h1, Ssh.signingKeyAlgs]; decide
  by_cases h2 : sliceBytes sl = SshSpec.«name» "ssh-rsa"
  · simp [h2, Ssh.signingKeyAlgs]; decide
  by_cases h3 : sliceBytes sl = SshSpec.«name» "pgp-sign-rsa"
  · simp [h3, Ssh.signingKeyAlgs]; decide
  by_cases h4 : sliceBytes sl = SshSpec.«name» "pgp-sign-dss"
  · simp [h4, Ssh.signingKeyAlgs]; decide
  by_cases h5 : sliceBytes sl = SshSpec.«name» "rsa-sha2-256"
  · simp [h5, Ssh.signingKeyAlgs]; decide
  by_cases h6 : sliceBytes sl = SshSpec.«name» "rsa-sha2-512"
  · simp [h6, Ssh.signingKeyAlgs]; decide
  simp only [h1, h2, h3, h4, h5, h6, decide_false, Bool.false_eq_true, ↓reduceIte]
  simp only [Ssh.signingKeyAlgs, List.mem_cons, List.not_mem_nil, or_false]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h; exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
  · rintro (h | h | h | h | h | h | h)
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
    · exact absurd h h4
    · exact absurd h h5
    · exact absurd h h6
    · exact h

/-- RFC 4253 section 8, RFC 9142 section 3.2.2: the three DH methods the engine runs, as
the spec names them (`SshSpec.kexOf`). -/
theorem kex_of_spec (sl : Slice Std.U8) :
    ∃ o, names.kex_of sl = ok o ∧ o.map kexMethod = SshSpec.kexOf (sliceBytes sl) := by
  simp only [names.kex_of, index_full, bind_ok, slice_eq_spec, group1_name, group14_name,
    group14_sha256_name, SshSpec.kexOf]
  by_cases h1 : sliceBytes sl = SshSpec.«name» "diffie-hellman-group1-sha1"
  · refine ⟨some .Group1Sha1, ?_, ?_⟩
    · rw [decide_eq_true h1]; rfl
    · rw [ite_eq_left h1]; rfl
  rw [decide_eq_false h1, ite_eq_right h1]
  by_cases h2 : sliceBytes sl = SshSpec.«name» "diffie-hellman-group14-sha1"
  · refine ⟨some .Group14Sha1, ?_, ?_⟩
    · rw [decide_eq_true h2]; rfl
    · rw [ite_eq_left h2]; rfl
  rw [decide_eq_false h2, ite_eq_right h2]
  by_cases h3 : sliceBytes sl = SshSpec.«name» "diffie-hellman-group14-sha256"
  · refine ⟨some .Group14Sha256, ?_, ?_⟩
    · rw [decide_eq_true h3]; rfl
    · rw [ite_eq_left h3]; rfl
  rw [decide_eq_false h3, ite_eq_right h3]
  exact ⟨none, rfl, rfl⟩

/-- The engine's DH admission is `Ssh.dhGroupOf` being some. -/
theorem kex_of_is_some (sl : Slice Std.U8) :
    ∃ o, names.kex_of sl = ok o ∧ o.isSome = (Ssh.dhGroupOf (sliceBytes sl)).isSome := by
  obtain ⟨o, h, hv⟩ := kex_of_spec sl
  refine ⟨o, h, ?_⟩
  rw [← SshSpec.kexOf_isSome, ← hv]
  cases o <;> rfl

/-- The spec's admission test of a category. -/
def admitted : engine.Admit → Ssh.Bytes → Bool
  | .Any => fun _ => true
  | .HostKey => fun a => decide (a ∈ Ssh.signingKeyAlgs)

theorem admits_spec (keep : engine.Admit) (sl : Slice Std.U8) :
    engine.admits keep sl = ok (admitted keep (sliceBytes sl)) := by
  cases keep
  · rfl
  · simp [engine.admits, is_signing_key_spec, admitted]

/-- The first element with a property is the one at the first index with it. -/
theorem find_findIdx {α : Type} (l : List α) (p : α → Bool) :
    l.find? p = (l.findIdx? p).bind (l[·]?) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons, List.findIdx?_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      cases xs.findIdx? p <;> simp
    · simp

section
variable {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
  {m : Model B N M A} {c : SshSpec.Config} {w : W}

theorem choose_loop_spec (laws : Laws bi wi ai m c w) (client server : Slice B)
    (keep : engine.Admit) :
    ∀ (k : Nat) (pos : Usize), client.val.length - pos.val = k → pos.val ≤ client.val.length →
      ∃ r, engine.choose_loop bi.coreconvertAsRefSelfSliceU8Inst client server keep pos = ok r ∧
        r.map (·.val) = (((client.val.drop pos.val).map m.bytes).findIdx?
          (fun x => admitted keep x && (server.val.map m.bytes).contains x)).map (· + pos.val) := by
  intro k
  induction k with
  | zero =>
    intro pos hk hp
    have stop : ¬ pos < Slice.len client := by
      have : (Slice.len client).val = client.val.length := Slice.len_val client
      scalar_tac
    refine ⟨none, ?_, ?_⟩
    · rw [engine.choose_loop]
      simp only [stop, ↓reduceIte]
    · rw [List.drop_eq_nil_of_le (by omega)]
      rfl
  | succ k ih =>
    intro pos hk hp
    have hpx : pos.val < client.val.length := by omega
    have go : pos < Slice.len client := by
      have : (Slice.len client).val = client.val.length := Slice.len_val client
      scalar_tac
    have vcap := client.property
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    obtain ⟨sl, hsl, hslv⟩ := as_ref_bytes laws client.val[pos.val]
    have idx : Slice.index_usize client pos = ok client.val[pos.val] := by
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec client pos (by scalar_tac))
      rw [hx]
      congr 1
    have split : client.val.drop pos.val = client.val[pos.val] :: client.val.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    obtain ⟨r, hr, hrv⟩ := ih p1 (by omega) (by omega)
    rw [engine.choose_loop, split]
    simp only [go, ↓reduceIte, idx, bind_ok, hsl, admits_spec, List.map_cons,
      List.findIdx?_cons, hslv]
    cases ha : admitted keep (m.bytes client.val[pos.val])
    · simp only [Bool.false_eq_true, ↓reduceIte, hp1, bind_ok, Bool.false_and, hr]
      refine ⟨r, rfl, ?_⟩
      rw [hrv, hp1v, Option.map_map]
      congr 1
      funext i
      simp only [Function.comp]
      omega
    · simp only [↓reduceIte, contains_spec laws, hslv, Bool.true_and]
      cases hc : (server.val.map m.bytes).contains (m.bytes client.val[pos.val])
      · simp only [Bool.false_eq_true, ↓reduceIte, hp1, bind_ok, hr]
        refine ⟨r, rfl, ?_⟩
        rw [hrv, hp1v, Option.map_map]
        congr 1
        funext i
        simp only [Function.comp]
        omega
      · simp

/-- RFC 4253 section 7.1: the position of the client's first admitted name
that the server lists. -/
theorem choose_spec (laws : Laws bi wi ai m c w) (client server : Slice B) (keep : engine.Admit) :
    ∃ r, engine.choose bi.coreconvertAsRefSelfSliceU8Inst client server keep = ok r ∧
      r.map (·.val) = (client.val.map m.bytes).findIdx?
        (fun x => admitted keep x && (server.val.map m.bytes).contains x) := by
  obtain ⟨r, hr, hrv⟩ := choose_loop_spec laws client server keep _ 0#usize rfl (by simp)
  refine ⟨r, hr, ?_⟩
  rw [hrv]
  simp

/-- RFC 4253 section 7.1 (`Ssh.chooseFirst`): the chosen name is the client's
first admitted name that the server also lists. -/
theorem chosen_spec (laws : Laws bi wi ai m c w) (client server : Slice B) (keep : engine.Admit)
    (r : Option Usize) (hrv : r.map (·.val) = (client.val.map m.bytes).findIdx?
        (fun x => admitted keep x && (server.val.map m.bytes).contains x)) :
    ∃ r', engine.chosen bi.corecloneCloneInst client r = ok r' ∧
      r'.map m.bytes = Ssh.chooseFirst ((client.val.map m.bytes).filter (admitted keep))
        (server.val.map m.bytes) := by
  unfold Ssh.chooseFirst
  have pred : (fun a => decide (admitted keep a = true ∧
      (server.val.map m.bytes).contains a = true)) =
      (fun x => admitted keep x && (server.val.map m.bytes).contains x) := by
    funext a
    cases admitted keep a <;> cases (server.val.map m.bytes).contains a <;> rfl
  rw [List.find?_filter, pred, find_findIdx, ← hrv]
  cases r with
  | none => exact ⟨none, rfl, rfl⟩
  | some pos =>
    have lt : pos.val < client.val.length := by
      have := hrv.symm
      rw [Option.map_some] at this
      have := (List.findIdx?_eq_some_iff_getElem.mp this).1
      simpa using this
    refine ⟨some client.val[pos.val], ?_, ?_⟩
    · simp [engine.chosen, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem lt,
        laws.cloneBytes]
    · simp [List.getElem?_eq_getElem lt]

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

/-- One category of `negotiate`: the choice, then the chosen name. -/
theorem pick_spec (laws : Laws bi wi ai m c w) (client server : alloc.vec.Vec B)
    (keep : engine.Admit) :
    ∃ o r, engine.choose bi.coreconvertAsRefSelfSliceU8Inst (alloc.vec.Vec.deref client)
        (alloc.vec.Vec.deref server) keep = ok o ∧
      engine.chosen bi.corecloneCloneInst (alloc.vec.Vec.deref client) o = ok r ∧
      r.map m.bytes = Ssh.chooseFirst ((client.val.map m.bytes).filter (admitted keep))
        (server.val.map m.bytes) := by
  obtain ⟨o, ho, hov⟩ := choose_spec laws (alloc.vec.Vec.deref client)
    (alloc.vec.Vec.deref server) keep
  obtain ⟨r, hr, hrv⟩ := chosen_spec laws _ _ keep o hov
  rw [deref_val, deref_val] at hrv
  exact ⟨o, r, ho, hr, hrv⟩

theorem filter_any (l : List Ssh.Bytes) : l.filter (admitted .Any) = l := List.filter_true l

/-- RFC 4253 section 7.1, RFC 8308 section 2.2: the engine's negotiation is
the spec's, both ways: it fails exactly when a category has no common
admitted algorithm or the client's first common key exchange name is not a
DH method, and otherwise picks the spec's algorithms. -/
theorem negotiate_spec (laws : Laws bi wi ai m c w) (k o : types.KexInit B) :
    ∃ r, engine.negotiate bi.corecloneCloneInst bi.coreconvertAsRefSelfSliceU8Inst k o = ok r ∧
      r.map (negotiated m) = SshSpec.negotiate (kex m k) (kex m o) := by
  obtain ⟨_, h, hc, hh, hv⟩ := pick_spec laws k.host_key o.host_key .HostKey
  obtain ⟨_, x, xc, xh, xv⟩ := pick_spec laws k.kex o.kex .Any
  obtain ⟨_, e1, e1c, e1h, e1v⟩ := pick_spec laws k.enc_c2s o.enc_c2s .Any
  obtain ⟨_, e2, e2c, e2h, e2v⟩ := pick_spec laws k.enc_s2c o.enc_s2c .Any
  obtain ⟨_, m1, m1c, m1h, m1v⟩ := pick_spec laws k.mac_c2s o.mac_c2s .Any
  obtain ⟨_, m2, m2c, m2h, m2v⟩ := pick_spec laws k.mac_s2c o.mac_s2c .Any
  obtain ⟨_, c1, c1c, c1h, c1v⟩ := pick_spec laws k.comp_c2s o.comp_c2s .Any
  obtain ⟨_, c2, c2c, c2h, c2v⟩ := pick_spec laws k.comp_s2c o.comp_s2c .Any
  simp only [filter_any] at xv e1v e2v m1v m2v c1v c2v
  have hostF : (k.host_key.val.map m.bytes).filter (· ∈ Ssh.signingKeyAlgs) =
      (k.host_key.val.map m.bytes).filter (admitted .HostKey) := rfl
  cases x with
  | none =>
    unfold engine.negotiate
    simp only [hc, hh, xc, xh, bind_ok]
    unfold SshSpec.negotiate SshSpec.firstCommon
    simp only [kex]
    rw [hostF, ← hv, ← xv]
    cases h <;> simp
  | some kx =>
    obtain ⟨sl, hsl, hslv⟩ := as_ref_bytes laws kx
    obtain ⟨ko, hko, hkov⟩ := kex_of_is_some sl
    rw [hslv] at hkov
    unfold engine.negotiate
    simp only [hc, hh, xc, xh, hsl, hko, e1c, e1h, e2c, e2h, m1c, m1h, m2c, m2h, c1c, c1h, c2c,
      c2h, bind_ok]
    unfold SshSpec.negotiate SshSpec.firstCommon
    simp only [kex]
    rw [hostF, ← hv, ← xv, ← e1v, ← e2v, ← m1v, ← m2v, ← c1v, ← c2v]
    cases h <;> cases ko <;> cases e1 <;> cases e2 <;> cases m1 <;> cases m2 <;> cases c1 <;>
      cases c2 <;>
      simp [negotiated, Option.filter, core.option.Option.is_none, ← hkov]


/-- Two name-lists start with the same name. -/
theorem same_first_spec (laws : Laws bi wi ai m c w) (a b : Slice B) :
    engine.same_first bi.coreconvertAsRefSelfSliceU8Inst a b =
      ok (decide ((a.val.map m.bytes).head? = (b.val.map m.bytes).head?)) := by
  have get : ∀ l : Slice B, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice B) l
      0#usize = ok l.val.head? := by
    intro l
    cases hl : l.val with
    | nil => simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, hl]
    | cons y ys =>
      simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, hl]
  unfold engine.same_first
  rw [get a, get b]
  simp only [bind_ok]
  cases a.val with
  | nil =>
    cases b.val with
    | nil => simp
    | cons y ys => simp
  | cons x xs =>
    cases b.val with
    | nil => simp
    | cons y ys =>
      obtain ⟨sx, hsx, vx⟩ := as_ref_bytes laws x
      obtain ⟨sy, hsy, vy⟩ := as_ref_bytes laws y
      simp only [List.head?_cons, hsx, hsy, bind_ok, slice_eq_spec, vx, vy, List.map_cons,
        Option.some.injEq]

/-- RFC 4253 sections 7 and 7.1: once negotiation succeeded, the guess was
wrong (`SshSpec.wrongGuess`) exactly when the client said one follows and its
first kex or host key algorithm is not the server's first one. -/
theorem wrong_guess_spec (laws : Laws bi wi ai m c w) (k own : types.KexInit B)
    (n : types.Negotiated B)
    (hn : SshSpec.negotiate (kex m k) (kex m own) = some (negotiated m n)) :
    engine.wrong_guess bi.coreconvertAsRefSelfSliceU8Inst k own =
      ok (SshSpec.wrongGuess (kex m k) (kex m own)) := by
  unfold engine.wrong_guess SshSpec.wrongGuess
  rw [hn]
  cases hf : k.first_kex_follows
  · simp [kex, hf]
  · have fk := same_first_spec laws (alloc.vec.Vec.deref k.kex) (alloc.vec.Vec.deref own.kex)
    have fh := same_first_spec laws (alloc.vec.Vec.deref k.host_key)
      (alloc.vec.Vec.deref own.host_key)
    rw [deref_val, deref_val] at fk fh
    simp only [↓reduceIte, bind_ok, fk, fh, kex, hf, Bool.true_and]
    by_cases a : (k.kex.val.map m.bytes).head? = (own.kex.val.map m.bytes).head?
    · rw [decide_eq_true a, a, bne_self_eq_false, Bool.false_or]
      simp only [↓reduceIte]
      by_cases b : (k.host_key.val.map m.bytes).head? = (own.host_key.val.map m.bytes).head?
      · rw [decide_eq_true b, b, bne_self_eq_false]
        rfl
      · rw [decide_eq_false b, bne_iff_ne.mpr b]
        rfl
    · rw [decide_eq_false a, bne_iff_ne.mpr a, Bool.true_or]
      rfl

end

end SshRefines

#print axioms SshRefines.negotiate_spec
#print axioms SshRefines.wrong_guess_spec
