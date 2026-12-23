import SshProofs.Effect.Ident.Body

/-! # Identification receiving effects (`read_line`, `recv_line`, `recv_client_ident`, `recv_server_line`, `recv_server_ident`) -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshIdent

open Ssh SshPacket SshIdentFacts

theorem max_line_val : ident.MAX_LINE.val = 255 := by
  simp [ident.MAX_LINE]

/-! ## A line, once its LF is found -/

/-- `read_line` reads the line before the LF at `lf` as `readBody` does for
the side (`client`): the identification within the line, and the bytes
after its LF. -/
theorem read_line_spec (mode : ident.IdentMode) (bytes : Slice U8) (lf : Usize) (client : Bool)
    (h : lf.val < bytes.length) :
    ident.read_line mode bytes lf client ⦃ r => match r with
      | .Ok (i, n) => readBody (acceptsOf client) (modeOf mode) ((octs bytes.val).take lf.val)
            ((octs bytes.val).drop (lf.val + 1)) =
          .ok (identOf bytes.val i, (octs bytes.val).drop n.val) ∧
          n.val = lf.val + 1 ∧ IdentIn lf.val i
      | .Err er => readBody (acceptsOf client) (modeOf mode) ((octs bytes.val).take lf.val)
            ((octs bytes.val).drop (lf.val + 1)) = .error (errOf bytes.val er) ∧
          ErrIn lf.val er ⦄ := by
  have hacc : (acceptsOf client).contains (nm "2.0") = true := by cases client <;> decide
  unfold ident.read_line readBody
  step with strip_cr_spec mode bytes lf h
  cases r with
  | Ok e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨hel, hst⟩ := r_post
    rw [hst]
    simp only
    step with starts_ssh_spec bytes e (by omega)
    split
    · rename_i hb
      rw [hb] at b_post
      rw [← b_post]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h4 : 4 ≤ e.val := by
        have := b_post.symm
        rw [startsWithSSH_take] at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      step with quick_body_spec bytes e (by omega) b_post.symm
      split
      · step with parse_body_spec bytes e client h4 (by omega)
        split
        · rename_i i _
          obtain ⟨hp, hin⟩ := r1_post
          rw [hp]
          step as ⟨n, hn⟩
          exact ⟨by rw [hn], hn, identIn_mono (by omega) hin⟩
        · rename_i er _
          obtain ⟨hp, hin⟩ := r1_post
          rw [hp]
          simp only [WP.spec_ok]
          exact ⟨trivial, errIn_mono (by omega) hin⟩
      · rename_i _ i
        obtain ⟨hp, hin⟩ := o_post i rfl
        rw [hp _ hacc]
        step as ⟨n, hn⟩
        exact ⟨by rw [hn], hn, identIn_mono (by omega) hin⟩
    · rename_i hb
      have hf : b = false := by simpa using hb
      rw [hf] at b_post
      rw [← b_post]
      simp [WP.spec_ok, errOf, ErrIn]
  | Err er =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have residual :
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (ident.Ident × Usize) (core.convert.FromSame ident.IdentError)
          (.Err er) = ok (.Err er) := by
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rw [residual]
    simp only at r_post
    rw [r_post]
    simp only [WP.spec_ok]
    refine ⟨trivial, ?_⟩
    cases er
    case VersionNotSupported sp =>
      exfalso
      unfold stripCR at r_post
      split at r_post
      · cases r_post
      · split at r_post <;> cases r_post
    all_goals trivial


/-! ## Reading an identification line -/

/-- `recv_line` reads the line at the front of `bytes` as `readIdentLine`
does for the side (`client`), for every input and every count `scanned` of
front bytes known to hold no LF (0 always qualifies). -/
theorem recv_line_spec (mode : ident.IdentMode) (bytes : Slice U8) (scanned : Usize)
    (client : Bool) (hscan : ∀ j, j < scanned.val → bytes.val[j]? ≠ some 10#u8) :
    ident.recv_line mode bytes scanned client ⦃ r => match r with
      | .Ok (i, n) => readIdentLine (acceptsOf client) (modeOf mode) (octs bytes.val) =
          .ok (identOf bytes.val i, (octs bytes.val).drop n.val) ∧
          n.val ≤ bytes.length ∧ IdentIn bytes.length i
      | .Err er => readIdentLine (acceptsOf client) (modeOf mode) (octs bytes.val) =
          .error (errOf bytes.val er) ∧ ErrIn bytes.length er ⦄ := by
  have hbl : bytes.val.length = bytes.length := rfl
  have hlen : (octs bytes.val).length = bytes.length := by simp [Slice.length]
  have hmax : ident.MAX_LINE.val = 255 := by simp [ident.MAX_LINE]
  rw [readIdentLine_eq, hlen]
  unfold ident.recv_line
  have hite : ∀ (c : Prop) [Decidable c] (a b : Usize),
      (if c then (ok a : Result Usize) else ok b) = ok (if c then a else b) := by
    intro c _ a b; split <;> rfl
  simp only [hite, bind_ok]
  have hw : (if Slice.len bytes < ident.MAX_LINE then Slice.len bytes else ident.MAX_LINE).val =
      min bytes.length 255 := by
    split <;> scalar_tac
  generalize hwd : (if Slice.len bytes < ident.MAX_LINE then Slice.len bytes
    else ident.MAX_LINE) = w at hw
  have hf : (if scanned < w then scanned else w).val = min scanned.val w.val := by
    split <;> scalar_tac
  generalize hfd : (if scanned < w then scanned else w) = f at hf
  have hwl : w.val ≤ bytes.length := by omega
  have hfw : f.val ≤ w.val := by omega
  step with find_lf_spec bytes f w hfw hwl as ⟨lf, lf_post⟩
  have h10 : oct 10#u8 = 10 := rfl
  have htw : (octs bytes.val).take 255 = (octs bytes.val).take w.val := by
    rw [List.take_eq_take_iff]; simp only [octs_length]; omega
  have hsl : octs (bytes.val.slice f.val w.val) = ((octs bytes.val).take w.val).drop f.val := by
    simp only [List.slice, ← octs_take, ← octs_drop, List.drop_take]
  have htl : ((octs bytes.val).take 255).length = w.val := by
    simp only [List.length_take, octs_length]; omega
  have hK : runBefore 10 ((octs bytes.val).take 255) = lf.val := by
    rw [htw, lf_post, hsl]
    apply runBefore_split
    · simp only [List.length_take, octs_length]; omega
    · intro j hj
      have hb := hscan j (by omega)
      intro hc
      apply hb
      have : (octs bytes.val)[j]? = some (oct 10#u8) := by
        rw [List.getElem?_take] at hc
        simp only [show j < w.val by omega, ↓reduceIte] at hc
        simpa [h10] using hc
      exact (octs_getElem? _ _ _).mp this
  have hKle := runBefore_le 10 ((octs bytes.val).take 255)
  rw [hK]
  split
  · rename_i hlw
    have hlv : lf.val = min bytes.length 255 := by rw [hlw]; exact hw
    simp only [hlv, ↓reduceIte]
    split
    · rename_i hm
      have : min bytes.length 255 = 255 := by rw [← hw, hm, hmax]
      simp only [WP.spec_ok, this, ↓reduceIte, errOf, ErrIn, and_true]
    · rename_i hm
      have : ¬ min bytes.length 255 = 255 := by
        intro h; apply hm; apply UScalar.eq_of_val_eq; rw [hw, h, hmax]
      simp only [WP.spec_ok, this, ↓reduceIte, errOf, ErrIn, and_true]
  · rename_i hlw
    have hlv : ¬ lf.val = min bytes.length 255 := by
      intro h; apply hlw; apply UScalar.eq_of_val_eq; omega
    simp only [hlv, ↓reduceIte]
    have hlt : lf.val < bytes.length := by
      have h1 : lf.val ≤ w.val := by rw [← hK, ← htl]; exact hKle
      have h2 : lf.val ≠ w.val := fun h => hlw (UScalar.eq_of_val_eq h)
      omega
    apply WP.spec_mono (read_line_spec mode bytes lf client hlt)
    rintro (⟨i, n⟩ | er) hr
    · obtain ⟨hp, hn, hin⟩ := hr
      exact ⟨hp, by omega, identIn_mono (by omega) hin⟩
    · exact ⟨hr.1, errIn_mono (by omega) hr.2⟩

/-- `recvClientIdent`: for every input and every count `scanned` of front
bytes known to hold no LF (0 always qualifies), `recv_client_ident`
returns, and gives exactly what `recvClientIdent` gives: the
identification's spans and where the bytes after its line start, or the
same error. -/
theorem recv_client_ident_spec (mode : ident.IdentMode) (bytes : Slice U8) (scanned : Usize)
    (hscan : ∀ j, j < scanned.val → bytes.val[j]? ≠ some 10#u8) :
    ident.recv_client_ident mode bytes scanned ⦃ r => match r with
      | .Ok (i, n) => Ssh.recvClientIdent (modeOf mode) (octs bytes.val) =
          .ok (identOf bytes.val i, (octs bytes.val).drop n.val) ∧
          n.val ≤ bytes.length ∧ IdentIn bytes.length i
      | .Err er => Ssh.recvClientIdent (modeOf mode) (octs bytes.val) =
          .error (errOf bytes.val er) ∧ ErrIn bytes.length er ⦄ := by
  unfold ident.recv_client_ident
  rw [recvClientIdent_eq]
  exact recv_line_spec mode bytes scanned false hscan

/-! ## The client reading the server's lines -/

/-- Postcondition of `recv_server_line` when a preamble line was skipped. -/
structure PreambleLineOk (mode : ident.IdentMode) (bytes : Slice U8) (n : Usize) : Prop where
  pos : 0 < n.val
  le_len : n.val ≤ bytes.length
  no_lf : runBefore 10 ((octs bytes.val).take (n.val - 1)) = n.val - 1
  split_eq : octs bytes.val =
    (octs bytes.val).take (n.val - 1) ++ 10 :: (octs bytes.val).drop n.val
  rec_eq : recvServerIdent (modeOf mode) (octs bytes.val) =
    (match recvServerIdent (modeOf mode) ((octs bytes.val).drop n.val) with
      | .ok (ls, i, r) => .ok (dropCR ((octs bytes.val).take (n.val - 1)) :: ls, i, r)
      | .error e => .error e)

theorem recv_server_line_spec (mode : ident.IdentMode) (bytes : Slice U8) (scanned : Usize)
    (hscan : ∀ j, j < scanned.val → bytes.val[j]? ≠ some 10#u8) :
    ident.recv_server_line mode bytes scanned ⦃ r => match r with
      | .Ok (.Ident i n) => recvServerIdent (modeOf mode) (octs bytes.val) =
          .ok ([], identOf bytes.val i, (octs bytes.val).drop n.val) ∧
          n.val ≤ bytes.length ∧ IdentIn bytes.length i
      | .Ok (.Other n) => PreambleLineOk mode bytes n
      | .Err er => recvServerIdent (modeOf mode) (octs bytes.val) = .error (errOf bytes.val er) ∧
          ErrIn bytes.length er ⦄ := by
  have hbl : bytes.val.length = bytes.length := rfl
  have hlen : (octs bytes.val).length = bytes.length := by simp [Slice.length]
  have htake : (octs bytes.val).take (Slice.len bytes).val = octs bytes.val := by
    rw [Slice.len_val, List.take_of_length_le (by rw [hlen])]
  unfold ident.recv_server_line
  obtain ⟨b, hb0, b_post⟩ := Library.ok_of_spec
    (starts_ssh_spec bytes (Slice.len bytes) (by simp))
  dsimp only
  rw [hb0, bind_ok]
  rw [htake] at b_post
  split
  · rename_i hb
    rw [hb] at b_post
    rw [recvServerIdent_ssh _ _ b_post.symm]
    step with recv_line_spec mode bytes scanned true hscan
    split
    · rename_i _ p
      obtain ⟨i, n⟩ := p
      obtain ⟨hp, hn, hin⟩ := r_post
      show (ok (core.result.Result.Ok (ident.ServerLine.Ident i n)) : Result _) ⦃ _ ⦄
      simp only [WP.spec_ok]
      rw [show acceptsOf true = clientAccepts from rfl] at hp
      rw [hp]
      exact ⟨rfl, hn, hin⟩
    · rename_i er _
      obtain ⟨hp, hin⟩ := r_post
      simp only [WP.spec_ok]
      rw [show acceptsOf true = clientAccepts from rfl] at hp
      rw [hp]
      exact ⟨rfl, hin⟩
  · rename_i hb
    have hb' : startsWithSSH (octs bytes.val) = false := by
      rw [← b_post]; simpa using hb
    rw [recvServerIdent_other _ _ hb', splitLine_eq]
    have hite : ∀ (c : Prop) [Decidable c] (a b : Usize),
        (if c then (ok a : Result Usize) else ok b) = ok (if c then a else b) := by
      intro c _ a b; split <;> rfl
    simp only [hite, bind_ok]
    have hf : (if scanned < Slice.len bytes then scanned else Slice.len bytes).val =
        min scanned.val bytes.length := by
      split <;> scalar_tac
    generalize hfd : (if scanned < Slice.len bytes then scanned else Slice.len bytes) = f at hf
    have hfl : f.val ≤ (Slice.len bytes).val := by rw [Slice.len_val]; omega
    step with find_lf_spec bytes f (Slice.len bytes) hfl (by rw [Slice.len_val]) as ⟨lf, lf_post⟩
    have h10 : oct 10#u8 = 10 := rfl
    have hsl : octs (bytes.val.slice f.val (Slice.len bytes).val) = (octs bytes.val).drop f.val := by
      rw [Slice.len_val, List.slice, List.take_of_length_le, octs_drop]
      simp only [List.length_drop]; omega
    have hK : runBefore 10 (octs bytes.val) = lf.val := by
      rw [lf_post, hsl]
      apply runBefore_split
      · simp only [octs_length]; omega
      · intro j hj hc
        apply hscan j (by omega)
        have : (octs bytes.val)[j]? = some (oct 10#u8) := by simpa [h10] using hc
        exact (octs_getElem? _ _ _).mp this
    have hKle := runBefore_le 10 (octs bytes.val)
    split
    · rename_i hlw
      have hlv : lf.val = bytes.length := by rw [hlw]; simp
      have hno : ¬ runBefore 10 (octs bytes.val) < (octs bytes.val).length := by
        rw [hK, hlen]; omega
      simp only [hno, ↓reduceIte, WP.spec_ok, errOf, ErrIn, and_true]
    · rename_i hlw
      have hlv : lf.val ≠ bytes.length := fun h => hlw (by
        apply UScalar.eq_of_val_eq; simp [h])
      have hlt : runBefore 10 (octs bytes.val) < (octs bytes.val).length := by
        rw [hK, hlen]; rw [hK] at hKle; rw [hlen] at hKle; omega
      step as ⟨n, hn⟩
      have hnv : n.val - 1 = runBefore 10 (octs bytes.val) := by omega
      exact {
        pos := by omega
        le_len := by rw [hlen] at hlt; omega
        no_lf := by rw [hnv]; exact runBefore_take_self 10 _
        split_eq := by
          rw [hnv, show n.val = runBefore 10 (octs bytes.val) + 1 by omega]
          exact runBefore_cut 10 _ hlt
        rec_eq := by
          rw [recvServerIdent_other _ _ hb', splitLine_eq]
          simp only [hlt, ↓reduceIte]
          rw [hnv, show n.val = runBefore 10 (octs bytes.val) + 1 by omega]
          rfl
      }

/-! ## Spans further on -/

theorem take_cut (T R : Bytes) (x : UInt8) (m : Nat) (h : T.length < m) :
    (T ++ x :: R).take m = T ++ x :: R.take (m - T.length - 1) := by
  induction T generalizing m with
  | nil =>
    cases m with
    | zero => simp at h
    | succ m => simp
  | cons b T ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      simp only [List.length_cons] at h
      have e : m + 1 - (T.length + 1) - 1 = m - T.length - 1 := by omega
      rw [List.cons_append, List.take_succ_cons, ih m (by omega), List.length_cons, e]
      rfl

theorem shift_spec (sp : fictionet_codec.parse.Span) (a : Usize)
    (h : sp.start.val ≤ sp.end.val) (hm : sp.end.val + a.val ≤ Usize.max) :
    ident.shift sp a ⦃ sp' => sp'.start.val = sp.start.val + a.val ∧
      sp'.end.val = sp.end.val + a.val ⦄ := by
  unfold ident.shift
  step*

theorem spanOf_drop (l : List U8) (sp : fictionet_codec.parse.Span) (a : Nat)
    (sp' : fictionet_codec.parse.Span) (h1 : sp'.start.val = sp.start.val + a)
    (h2 : sp'.end.val = sp.end.val + a) :
    spanOf (l.drop a) sp = spanOf l sp' := by
  simp only [spanOf, List.slice, List.drop_drop, h1, h2]
  congr 2
  · omega
  · congr 1; omega

/-- The slice from `at` to `at`: no other lines. -/
theorem preamble_empty (l : List U8) (a : Nat) : preambleLines (octs (l.slice a a)) = [] := by
  simp only [List.slice, Nat.sub_self, List.take_zero, octs, List.map_nil]
  rfl

/-- The client reading from byte `at`: where the other lines end, the
identification, and where the bytes after its line start, as
`recvServerIdent` reads the bytes from `at`. -/
theorem recv_server_ident_loop_spec (mode : ident.IdentMode) (bytes : Slice U8) (a : Usize)
    (ha : a.val ≤ bytes.length) :
    ident.recv_server_ident_loop mode bytes a ⦃ r => match r with
      | .Ok (p, i, n) => a.val ≤ p.val ∧ p.val ≤ bytes.length ∧
          recvServerIdent (modeOf mode) ((octs bytes.val).drop a.val) =
            .ok (preambleLines (octs (bytes.val.slice a.val p.val)), identOf bytes.val i,
              (octs bytes.val).drop n.val)
      | .Err er => recvServerIdent (modeOf mode) ((octs bytes.val).drop a.val) =
          .error (errOf bytes.val er) ⦄ := by
  have hbl : bytes.val.length = bytes.length := rfl
  have hmax : bytes.length ≤ Usize.max := by scalar_tac
  generalize hk : bytes.length - a.val = k
  induction k using Nat.strong_induction_on generalizing a with
  | _ k ih =>
  rw [ident.recv_server_ident_loop]
  split
  · rename_i hlt
    have hlt' : a.val < bytes.length := by simpa [Slice.len_val] using hlt
    step
    have hso : octs s.val = (octs bytes.val).drop a.val := by rw [s_post, octs_drop]
    have hsl : s.length = bytes.length - a.val := s_post1
    step with recv_server_line_spec mode s 0#usize (by intro j hj; simp at hj)
    rw [hso] at r_post
    rcases r with sl | er
    · rcases sl with nx | ⟨i, nx⟩
      · have hpos := r_post.pos
        have hle := r_post.le_len
        have hrun := r_post.no_lf
        have hcut := r_post.split_eq
        have hrec := r_post.rec_eq
        rw [hso] at hrun hcut hrec
        simp only
        step as ⟨a1, ha1⟩
        have hdd : ((octs bytes.val).drop a.val).drop nx.val = (octs bytes.val).drop a1.val := by
          rw [List.drop_drop]; congr 1; omega
        apply WP.spec_mono (ih (bytes.length - a1.val) (by omega) a1 (by omega) rfl)
        rintro (⟨p, i, n⟩ | er) h
        · obtain ⟨h1, h2, h3⟩ := h
          refine ⟨by omega, h2, ?_⟩
          rw [hrec, hdd, h3]
          simp only [Except.ok.injEq, Prod.mk.injEq, and_true]
          have hT : ((octs bytes.val).drop a.val).take (nx.val - 1) =
              ((octs bytes.val).drop a.val).take (nx.val - 1) := rfl
          have hTl : (((octs bytes.val).drop a.val).take (nx.val - 1)).length = nx.val - 1 := by
            simp only [List.length_take, List.length_drop, octs_length]; omega
          have hsplit : octs (bytes.val.slice a.val p.val) =
              ((octs bytes.val).drop a.val).take (nx.val - 1) ++
                10 :: octs (bytes.val.slice a1.val p.val) := by
            have hs1 : octs (bytes.val.slice a.val p.val) =
                ((octs bytes.val).drop a.val).take (p.val - a.val) := by
              simp only [List.slice, ← octs_take, ← octs_drop]
            have hs2 : octs (bytes.val.slice a1.val p.val) =
                ((octs bytes.val).drop a1.val).take (p.val - a1.val) := by
              simp only [List.slice, ← octs_take, ← octs_drop]
            rw [hs1, hs2, hcut, ← hdd, take_cut _ _ _ _ (by rw [hTl]; omega), hTl]
            congr 3
            omega
          rw [hsplit, preambleLines_line _ _ (by rw [hrun, hTl])]
        · rw [hrec, hdd, h]
      · obtain ⟨hrec, hle, hin⟩ := r_post
        obtain ⟨⟨hp1, hp2⟩, ⟨hs1, hs2⟩, hc⟩ := hin
        have hsv : s.val = bytes.val.drop a.val := s_post
        have hcomm : ∀ sp, i.comments = some sp → sp.start.val ≤ sp.end.val ∧
            sp.end.val ≤ s.length := hc
        have hfin : ∀ (id : ident.Ident) (n1 : Usize),
            id.proto.start.val = i.proto.start.val + a.val →
            id.proto.end.val = i.proto.end.val + a.val →
            id.software.start.val = i.software.start.val + a.val →
            id.software.end.val = i.software.end.val + a.val →
            id.comments.map (spanOf bytes.val) = i.comments.map (spanOf (bytes.val.drop a.val)) →
            n1.val = a.val + nx.val →
            a.val ≤ a.val ∧ a.val ≤ bytes.length ∧
              recvServerIdent (modeOf mode) ((octs bytes.val).drop a.val) =
                .ok (preambleLines (octs (bytes.val.slice a.val a.val)),
                  identOf bytes.val id,
                  (octs bytes.val).drop n1.val) := by
          intro id n1 h1 h2 h3 h4 h5 h6
          refine ⟨le_refl _, by omega, ?_⟩
          rw [hrec, preamble_empty, hsv, h6, List.drop_drop]
          simp only [identOf, h5, spanOf_drop bytes.val i.proto a.val id.proto h1 h2,
            spanOf_drop bytes.val i.software a.val id.software h3 h4]
        dsimp only
        cases hci : i.comments with
        | none =>
          simp only [core.option.Option.map_none, bind_ok]
          step with shift_spec i.proto a hp1 (by omega) as ⟨q1, hq1, hq1'⟩
          step with shift_spec i.software a hs1 (by omega) as ⟨q2, hq2, hq2'⟩
          step as ⟨n1, hn1⟩
          exact hfin _ n1 hq1 hq1' hq2 hq2' (by rw [hci]; rfl) hn1
        | some sp =>
          simp only [core.option.Option.map_some,
            ident.recv_server_ident.closure.Insts.CoreOpsFunctionFnOnceTupleSpanSpan.call_once]
          obtain ⟨hc1, hc2⟩ := hcomm sp hci
          have shifted : (do
              let position ← ident.shift sp a
              ok (some position)) ⦃ cm =>
                cm.map (spanOf bytes.val) = (some sp).map (spanOf (bytes.val.drop a.val)) ⦄ := by
            step with shift_spec sp a hc1 (by omega) as ⟨q, hq, hq'⟩
            simp only [Option.map_some, spanOf_drop bytes.val sp a.val q hq hq']
          step with shifted as ⟨cm, hcm⟩
          step with shift_spec i.proto a hp1 (by omega) as ⟨q1, hq1, hq1'⟩
          step with shift_spec i.software a hs1 (by omega) as ⟨q2, hq2, hq2'⟩
          step as ⟨n1, hn1⟩
          exact hfin _ n1 hq1 hq1' hq2 hq2' (by rw [hci]; exact hcm) hn1
    · obtain ⟨hrec, hin⟩ := r_post
      have hsv : s.val = bytes.val.drop a.val := s_post
      cases er
      case VersionNotSupported sp =>
        simp only [ErrIn, SpanIn] at hin
        step with shift_spec sp a hin.1 (by omega) as ⟨q, hq, hq'⟩
        rw [hrec]
        simp only [errOf, hsv]
        rw [spanOf_drop bytes.val sp a.val q hq hq']
      all_goals
        simp only [WP.spec_ok]
        rw [hrec]
        rfl
  · rename_i hge
    have hav : a.val = bytes.length := by
      have : ¬ a.val < bytes.length := by simpa [Slice.len_val] using hge
      omega
    simp only [WP.spec_ok, errOf]
    rw [hav, ← hbl, ← octs_length, List.drop_length]
    exact recvServerIdent_nil _

/-- The client reader returns the server's preamble, identification and
unconsumed suffix, or the specified error. Preamble bytes are represented
by a span of the caller's input. -/
theorem recv_server_ident_spec (mode : ident.IdentMode) (bytes : Slice U8) :
    ident.recv_server_ident mode bytes ⦃ r => match r with
      | .Ok (p, i, n) => p.val ≤ bytes.length ∧
          recvServerIdent (modeOf mode) (octs bytes.val) =
            .ok (preambleLines (octs (bytes.val.take p.val)), identOf bytes.val i,
              (octs bytes.val).drop n.val)
      | .Err er => recvServerIdent (modeOf mode) (octs bytes.val) =
          .error (errOf bytes.val er) ⦄ := by
  unfold ident.recv_server_ident
  apply WP.spec_mono (recv_server_ident_loop_spec mode bytes 0#usize (by scalar_tac))
  rintro (⟨p, i, n⟩ | er) h
  · simpa [List.slice] using h.2
  · simpa using h

/-! ## Writing the identification line -/

end SshIdent
