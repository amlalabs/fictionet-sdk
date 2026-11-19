import SshRefines.OpenLocal
import SshRefines.Answer

/-! # Answers to the peer's global requests

`answerGlobal_refines` (RFC 4254 sections 4, 7.1): the application answers
the oldest pending global request. `forward_result_spec` is
`SshSpec.forwardResult`: a granted tcpip-forward adds a local listener (with
the bound port as data for a reply-wanted zero-port request), a cancel
removes every equal listener (`drop_loop_spec`, against the spec's
`filter`), and anything else fails. The reply, when one is wanted, joins the
service queue. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-! ## Listener search -/

/-- The listener a forwarding names. -/
def target (m : Model B N M A) (addr : B) (port : Std.U32) : SshSpec.Forward :=
  ⟨m.bytes addr, u32 port⟩

/-- `same_forward` is equality of the forwardings as the spec reads them. -/
theorem same_forward_spec {bi : world.Bytes B} {wi : world.World W B N M}
    {ai : world.Accounts A B} {m : Model B N M A} {c : SshSpec.Config} {w : W}
    (laws : Laws bi wi ai m c w) (f : world.Forward B) (addr : B) (port : Std.U32) :
    connection.same_forward bi.coreconvertAsRefSelfSliceU8Inst f addr port =
      ok (decide (forward m f = target m addr port)) := by
  unfold connection.same_forward
  by_cases hp : f.port = port
  · obtain ⟨s1, h1, v1⟩ := laws.asRef f.address
    obtain ⟨s2, h2, v2⟩ := laws.asRef addr
    simp only [hp, ↓reduceIte, h1, h2, bind_ok, names.same, slice_eq_spec,
      sliceBytes, v1, v2]
    simp [forward, target, hp]
  · have : u32 f.port ≠ u32 port := fun e => hp (UScalar.eq_of_val_eq (u32_inj e))
    simp [hp, forward, target, this]

/-- The search loop of `local_forward`: from place `pos` on, the place of the
first listener equal to the target. -/
theorem local_forward_loop_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    {fs : List (world.Forward B)} (h : OrdHolds s.local_forwards fs) (addr : B) (port : Std.U32) :
    ∀ (k : Nat) (pos : Usize), fs.length - pos.val = k → pos.val ≤ fs.length →
      ∃ r, connection.Ssh.local_forward_loop bi wi s addr port pos = ok r ∧
        r.map (·.val) = ((fs.drop pos.val).findIdx?
          (fun f => decide (forward m f = target m addr port))).map (· + pos.val) := by
  intro k
  induction k with
  | zero =>
    intro pos hk hp
    have stop : ¬ pos < s.local_forwards.len := by have := h.1; scalar_tac
    refine ⟨none, ?_, ?_⟩
    · rw [connection.Ssh.local_forward_loop]
      simp only [ring.Ordered.impl.len, bind_ok, stop, ↓reduceIte]
    · rw [List.drop_eq_nil_of_le (by omega)]
      rfl
  | succ k ih =>
    intro pos hk hp
    have hpx : pos.val < fs.length := by omega
    have go : pos < s.local_forwards.len := by have := h.1; scalar_tac
    have cap := h.2.1
    have vcap := s.local_forwards.slots.property
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    have split : fs.drop pos.val = fs[pos.val] :: fs.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hpx
    rw [connection.Ssh.local_forward_loop, split, List.findIdx?_cons]
    simp only [ring.Ordered.impl.len, bind_ok, go, ↓reduceIte, OrderedProofs.get_spec h,
      List.getElem?_eq_getElem hpx, same_forward_spec laws]
    by_cases same : forward m fs[pos.val] = target m addr port
    · simp [same]
    · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte, hp1, bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih p1 (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hp1v, Option.map_map]
      congr 1
      funext x
      simp only [Function.comp]
      omega

/-- `local_forward` finds the first equal listener. -/
theorem local_forward_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    {fs : List (world.Forward B)} (h : OrdHolds s.local_forwards fs) (addr : B) (port : Std.U32) :
    ∃ r, connection.Ssh.local_forward bi wi ai s addr port = ok r ∧
      r.map (·.val) = fs.findIdx? (fun f => decide (forward m f = target m addr port)) := by
  obtain ⟨r, hr, hrv⟩ := local_forward_loop_spec bi wi ai m c s laws h addr port _ 0#usize rfl
    (by simp)
  have z : (0#usize : Usize).val = 0 := rfl
  refine ⟨r, hr, ?_⟩
  rw [hrv, z, List.drop_zero]
  simp

/-- A listener is found exactly when the spec's list holds it. -/
theorem findIdx_isSome_mem (m : Model B N M A) (fs : List (world.Forward B)) (t : SshSpec.Forward) :
    (fs.findIdx? (fun f => decide (forward m f = t))).isSome = decide (t ∈ fs.map (forward m)) := by
  rw [List.findIdx?_isSome]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]

/-- Erasing a place the filter drops keeps the filtered list. -/
theorem filter_eraseIdx_dropped {T : Type} (xs : List T) (q : T → Bool) (i : Nat)
    (hi : i < xs.length) (dropped : q xs[i] = false) :
    (xs.eraseIdx i).filter q = xs.filter q := by
  conv => rhs; rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi]
  rw [List.eraseIdx_eq_take_drop_succ, List.filter_append, List.filter_append, List.filter_cons,
    dropped]
  rfl

/-- `drop_local_forwards` removes every listener equal to the target, one
search and removal at a time (`SshSpec.forwardResult`'s `filter`). -/
theorem drop_loop_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (addr : B) (port : Std.U32) :
    ∀ (n : Nat) (s : engine.Ssh B W A N M) (fs : List (world.Forward B)),
      OrdHolds s.local_forwards fs → fs.length = n → Laws bi wi ai m c s.world →
      ∃ o', connection.Ssh.drop_local_forwards_loop bi wi ai port s addr =
          ok { s with local_forwards := o' } ∧
        OrdHolds o' (fs.filter (fun f => !decide (forward m f = target m addr port))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s fs h hn laws
    obtain ⟨r, hr, hrv⟩ := local_forward_spec bi wi ai m c s laws h addr port
    rw [connection.Ssh.drop_local_forwards_loop]
    simp only [hr, bind_ok]
    cases r with
    | none =>
      refine ⟨s.local_forwards, rfl, ?_⟩
      have none : fs.findIdx? (fun f => decide (forward m f = target m addr port)) = none := by
        rw [← hrv]; rfl
      rw [List.findIdx?_eq_none_iff] at none
      rw [List.filter_eq_self.mpr (fun f mem => by simp [none f mem])]
      exact h
    | some pos =>
      have found : fs.findIdx? (fun f => decide (forward m f = target m addr port)) =
          some pos.val := by rw [← hrv]; rfl
      obtain ⟨inside, hit, -⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      obtain ⟨o1, ho1, hh1⟩ := OrderedProofs.remove_spec h pos inside
      simp only [ho1, bind_ok]
      obtain ⟨o', ho', hh'⟩ := ih (fs.eraseIdx pos.val).length
        (by rw [List.length_eraseIdx_of_lt inside]; omega) { s with local_forwards := o1 }
        (fs.eraseIdx pos.val) hh1 rfl laws
      refine ⟨o', ho', ?_⟩
      rw [filter_eraseIdx_dropped fs _ pos.val inside (by simpa using hit)] at hh'
      exact hh'

/-- `granted` copies the listeners into a vector, in order. -/
theorem granted_loop_spec {bi : world.Bytes B} (cl : ∀ b, bi.corecloneCloneInst.clone b = ok b)
    {o : ring.Ordered (world.Forward B)} {fs : List (world.Forward B)} (h : OrdHolds o fs) :
    ∀ (k : Nat) (out : alloc.vec.Vec (world.Forward B)) (pos : Usize),
      fs.length - pos.val = k → pos.val ≤ fs.length →
      out.val.length + (fs.length - pos.val) ≤ Usize.max →
      ∃ v, connection.Ssh.granted_loop bi o out pos = ok v ∧ v.val = out.val ++ fs.drop pos.val := by
  intro k
  induction k with
  | zero =>
    intro out pos hk hp room
    have stop : ¬ pos < o.len := by have := h.1; scalar_tac
    refine ⟨out, ?_, ?_⟩
    · rw [connection.Ssh.granted_loop]
      simp only [ring.Ordered.impl.len, bind_ok, stop, ↓reduceIte]
    · rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
  | succ k ih =>
    intro out pos hk hp room
    have hpx : pos.val < fs.length := by omega
    have go : pos < o.len := by have := h.1; scalar_tac
    have cap := h.2.1
    have vcap := o.slots.property
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hp1v
    obtain ⟨out1, hout1, hout1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec out fs[pos.val] (by omega))
    have fclone : world.Forward.Insts.CoreCloneClone.clone bi.corecloneCloneInst fs[pos.val] =
        ok fs[pos.val] := by
      simp [world.Forward.Insts.CoreCloneClone.clone, cl, core.clone.impls.CloneU32.clone, lift]
    obtain ⟨v, hv, hvv⟩ := ih out1 p1 (by omega) (by omega) (by rw [hout1v]; simp; omega)
    refine ⟨v, ?_, ?_⟩
    · rw [connection.Ssh.granted_loop]
      simp only [ring.Ordered.impl.len, bind_ok, go, ↓reduceIte, OrderedProofs.get_spec h,
        List.getElem?_eq_getElem hpx, fclone, hout1, hp1, hv]
    · rw [hvv, hout1v, hp1v, List.drop_eq_getElem_cons hpx]
      simp

theorem granted_spec (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (cl : ∀ b, bi.corecloneCloneInst.clone b = ok b) (s : engine.Ssh B W A N M)
    {fs : List (world.Forward B)} (h : OrdHolds s.local_forwards fs) :
    ∃ v, connection.Ssh.granted bi wi ai s = ok v ∧ v.val = fs := by
  have vcap := s.local_forwards.slots.property
  have cap := h.2.1
  obtain ⟨v, hv, hvv⟩ := granted_loop_spec cl h _ (alloc.vec.Vec.with_capacity _ s.local_forwards.len)
    0#usize rfl (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)
  refine ⟨v, ?_, ?_⟩
  · simp only [connection.Ssh.granted, ring.Ordered.impl.len, bind_ok]
    exact hv
  · rw [hvv]
    simp [alloc.vec.Vec.with_capacity]

/-! ## The result of a forwarding request -/

/-- RFC 4254 section 7.1: the authenticated user is privileged, by the account
of the normalized name (`SshSpec.forwardResult`). -/
theorem privileged_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    (userFits : s.auth.accepted = true → Fits (c.normalizeUser (m.bytes s.auth.user))) :
    connection.Ssh.privileged bi wi ai s = ok (s.auth.accepted &&
      (m.accounts s.accounts (c.normalizeUser (m.bytes s.auth.user))).any (·.privileged)) := by
  unfold connection.Ssh.privileged
  cases ha : s.auth.accepted
  · simp
  · obtain ⟨who, hw, hwv⟩ := laws.normalizeUser s.auth.user (userFits ha)
    simp only [↓reduceIte, hw, bind_ok, laws.known, laws.privileged, hwv, Bool.true_and]
    cases m.accounts s.accounts (c.normalizeUser (m.bytes s.auth.user)) <;> simp

/-- The first five refusals of a tcpip-forward (`SshSpec.forwardResult`):
not authorized, port zero, a port past 65535, a privileged port for an
unprivileged user, or a reply-wanted zero-port request bound below 1024. -/
def refuseFirst (c : SshSpec.Config) (a : SshSpec.State) (want : Bool) (addr : Ssh.Bytes)
    (port actual : UInt32) : Bool :=
  !SshSpec.forwardAuthorized c a addr port || actual == 0 || decide (65536 ≤ actual.toNat) ||
    (decide (actual.toNat < 1024) &&
      !(a.auth.accepted && (a.accounts (c.normalizeUser a.auth.user)).any (·.privileged))) ||
    (decide (port = 0) && want && decide (actual.toNat < 1024))

theorem u32_eq_zero (x : Std.U32) : (u32 x = 0) ↔ x = 0#u32 := by
  constructor
  · intro e
    apply UScalar.eq_of_val_eq
    have := congrArg UInt32.toNat e
    rw [u32_toNat'] at this
    simpa using this
  · rintro rfl; rfl

/-- The refusal test of `forward_result`, as translated, is `refuseFirst`. -/
theorem refusal_eq (c : SshSpec.Config) (a : SshSpec.State) (addr : Ssh.Bytes)
    (port act : Std.U32) (pv b want : Bool)
    (hpv : pv = (a.auth.accepted && (a.accounts (c.normalizeUser a.auth.user)).any (·.privileged)))
    (hb : b = c.authorizeForward a.auth.user (Ssh.bindScope addr) (u32 port)) :
    (((((¬ ((((port = 0#u32) || (port >= 1024#u32)) || pv) && b)) || (act = 0#u32)) ||
      (act >= 65536#u32)) || ((act < 1024#u32) && (¬ pv))) ||
      (((port = 0#u32) && want) && (act < 1024#u32))) =
      refuseFirst c a want addr (u32 port) (u32 act) := by
  have q1 : (u32 port == 0) = decide (port = 0#u32) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, u32_eq_zero])
  have q2 : decide (u32 port = 0) = decide (port = 0#u32) := by simp only [u32_eq_zero]
  have q3 : decide (1024 ≤ (u32 port).toNat) = decide (port >= 1024#u32) := by
    rw [u32_toNat']; exact decide_eq_decide.mpr ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  have q4 : (u32 act == 0) = decide (act = 0#u32) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, u32_eq_zero])
  have q5 : decide (65536 ≤ (u32 act).toNat) = decide (act >= 65536#u32) := by
    rw [u32_toNat']; exact decide_eq_decide.mpr ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  have q6 : decide ((u32 act).toNat < 1024) = decide (act < 1024#u32) := by
    rw [u32_toNat']; exact decide_eq_decide.mpr ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  unfold refuseFirst SshSpec.forwardAuthorized
  rw [← hpv, ← hb, q1, q2, q3, q4, q5, q6]
  generalize decide (port = 0#u32) = x1
  generalize decide (port >= 1024#u32) = x2
  generalize decide (act = 0#u32) = x3
  generalize decide (act >= 65536#u32) = x4
  generalize decide (act < 1024#u32) = x5
  cases pv <;> cases b <;> cases want <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;>
    cases x5 <;> rfl

theorem forwardResult_tcpip (c : SshSpec.Config) (a : SshSpec.State) (want : Bool)
    (addr : Ssh.Bytes) (port allocated : UInt32) :
    SshSpec.forwardResult c a ⟨want, .tcpipForward addr port⟩ true allocated =
      (if refuseFirst c a want addr port (if port = 0 then allocated else port) ||
          !c.portAvailable (a.localForwards.map (fun f => (Ssh.bindScope f.address, f.port)))
            (Ssh.bindScope addr) (if port = 0 then allocated else port) ||
          decide ((⟨addr, if port = 0 then allocated else port⟩ : SshSpec.Forward) ∈ a.localForwards)
        then (a, false, [])
        else ({ a with localForwards := a.localForwards ++
            [⟨addr, if port = 0 then allocated else port⟩] }, true,
          if decide (port = 0) && want then
            c.codec.boundPortData (if port = 0 then allocated else port) else [])) := rfl

/-- RFC 4254 section 7.1: `forward_result` is `SshSpec.forwardResult` of the
view; only the local listeners change. -/
theorem forward_result_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (userFits : s.auth.accepted = true → Fits (c.normalizeUser (m.bytes s.auth.user)))
    (forwardsFit : (orderedList s.local_forwards).length < Usize.max)
    (q : engine.PendingGlobal B) (accepted : Bool) (allocated : Std.U32) :
    ∃ okb data lf, connection.Ssh.forward_result bi wi ai s q accepted allocated =
        ok ((okb, data), { s with local_forwards := lf }) ∧
      Wf { s with local_forwards := lf } ∧
      SshSpec.forwardResult c (view m c s) (pendingGlobal m q) accepted (u32 allocated) =
        (view m c { s with local_forwards := lf }, okb, m.bytes data) := by
  obtain ⟨e, he, hev⟩ := laws.empty
  have keep : ({ s with local_forwards := s.local_forwards } : engine.Ssh B W A N M) = s := rfl
  obtain ⟨want, req⟩ := q
  cases accepted
  case false =>
    refine ⟨false, e, s.local_forwards, ?_, wf, ?_⟩
    · simp [connection.Ssh.forward_result, he]
    · simp [SshSpec.forwardResult, hev]
  have h := wf.localForwards
  cases req
  case Other label data =>
    refine ⟨false, e, s.local_forwards, ?_, wf, ?_⟩
    · simp [connection.Ssh.forward_result, he]
    · simp [SshSpec.forwardResult, pendingGlobal, globalReq, hev]
  case CancelTcpipForward addr port =>
    obtain ⟨r, hr, hrv⟩ := local_forward_spec bi wi ai m c s laws h addr port
    have mem := findIdx_isSome_mem m (orderedList s.local_forwards) (target m addr port)
    rw [← hrv] at mem
    have lhs : (view m c s).localForwards = (orderedList s.local_forwards).map (forward m) := rfl
    cases r with
    | none =>
      have out : ¬ (⟨m.bytes addr, u32 port⟩ : SshSpec.Forward) ∈ (view m c s).localForwards := by
        rw [lhs]; simpa [target] using mem
      refine ⟨false, e, s.local_forwards, ?_, wf, ?_⟩
      · simp [connection.Ssh.forward_result, hr, he, core.option.Option.is_some]
      · simp [SshSpec.forwardResult, pendingGlobal, globalReq, hev, out]
    | some pos =>
      have inn : (⟨m.bytes addr, u32 port⟩ : SshSpec.Forward) ∈ (view m c s).localForwards := by
        rw [lhs]; simpa [target] using mem
      obtain ⟨o', ho', hh'⟩ := drop_loop_spec bi wi ai m c addr port _ s _ h rfl laws
      have lfWf : OrdWf o' := by unfold OrdWf; rw [orderedList_of_holds hh']; exact hh'
      have wf' : Wf { s with local_forwards := o' } :=
        { wf with localForwards := lfWf, caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
      refine ⟨true, e, o', ?_, wf', ?_⟩
      · simp [connection.Ssh.forward_result, hr, he, core.option.Option.is_some,
          connection.Ssh.drop_local_forwards, ho']
      · have lf : view m c { s with local_forwards := o' } =
            { view m c s with localForwards := (orderedList o').map (forward m) } := rfl
        have hf : ((fun f => f != (⟨m.bytes addr, u32 port⟩ : SshSpec.Forward)) ∘ forward m) =
            (fun f => !decide (forward m f = target m addr port)) := by
          funext f
          show (!(forward m f == target m addr port)) = !decide (forward m f = target m addr port)
          rw [Bool.not_inj_iff]
          exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq]; exact decide_eq_true_iff.symm)
        simp only [SshSpec.forwardResult, pendingGlobal, globalReq, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hev, inn]
        rw [lf, orderedList_of_holds hh', lhs, List.filter_map, hf]
  case TcpipForward addr port =>
    have hpv := privileged_spec bi wi ai m c s laws userFits
    have az := laws.authorizeForward s.auth.user addr port
    let act : Std.U32 := if port = 0#u32 then allocated else port
    have hite : (if port = 0#u32 then (ok allocated : Result Std.U32) else ok port) = ok act := by
      by_cases hp0 : port = 0#u32 <;> simp [act, hp0]
    have hactv : (if u32 port = 0 then u32 allocated else u32 port) = u32 act := by
      by_cases hp0 : port = 0#u32 <;> simp [act, hp0, u32_eq_zero]
    have R := refusal_eq c (view m c s) (m.bytes addr) port act
      (s.auth.accepted && (m.accounts s.accounts (c.normalizeUser (m.bytes s.auth.user))).any
        (·.privileged))
      (c.authorizeForward (m.bytes s.auth.user) (Ssh.bindScope (m.bytes addr)) (u32 port)) want
      rfl rfl
    simp only [pendingGlobal, globalReq]
    rw [forwardResult_tcpip, hactv]
    unfold connection.Ssh.forward_result
    simp only [↓reduceIte, hite, bind_ok, hpv, az]
    rw [R]
    cases hR : refuseFirst c (view m c s) want (m.bytes addr) (u32 port) (u32 act)
    case true =>
      refine ⟨false, e, s.local_forwards, by simp [he], wf, by simp [hev]⟩
    obtain ⟨gv, hg, hgv⟩ := granted_spec bi wi ai laws.cloneBytes s h
    have pa := laws.portAvailable (alloc.vec.Vec.deref gv) addr act
    have dv : (alloc.vec.Vec.deref gv).val = orderedList s.local_forwards := by
      simp [alloc.vec.Vec.deref, Slice.from_val, hgv]
    rw [dv] at pa
    have pav : (view m c s).localForwards.map (fun f => (Ssh.bindScope f.address, f.port)) =
        (orderedList s.local_forwards).map
          (fun f => (Ssh.bindScope (m.bytes f.address), u32 f.port)) := by
      simp [view, forward, Function.comp_def]
    rw [pav]
    simp only [hg, bind_ok, pa, Bool.false_or]
    cases hpa : c.portAvailable ((orderedList s.local_forwards).map
        (fun f => (Ssh.bindScope (m.bytes f.address), u32 f.port))) (Ssh.bindScope (m.bytes addr))
        (u32 act)
    case false =>
      refine ⟨false, e, s.local_forwards, by simp [he], wf, by simp [hev]⟩
    obtain ⟨r, hr, hrv⟩ := local_forward_spec bi wi ai m c s laws h addr act
    have mem := findIdx_isSome_mem m (orderedList s.local_forwards) (target m addr act)
    rw [← hrv] at mem
    have memv : decide ((⟨m.bytes addr, u32 act⟩ : SshSpec.Forward) ∈ (view m c s).localForwards) =
        (r.map (·.val)).isSome := by rw [mem]; rfl
    rw [memv]
    simp only [hr, bind_ok, core.option.Option.is_some, Bool.not_true, Bool.false_or]
    cases r with
    | some pos =>
      refine ⟨false, e, s.local_forwards, by simp [he], wf, by simp [hev]⟩
    | none =>
      obtain ⟨o1, ho1, hh1⟩ := OrderedProofs.push_spec h ⟨addr, act⟩ forwardsFit
      have lfWf : OrdWf o1 := by unfold OrdWf; rw [orderedList_of_holds hh1]; exact hh1
      have wf' : Wf { s with local_forwards := o1 } :=
        { wf with localForwards := lfWf, caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
      have cl := laws.cloneBytes addr
      obtain ⟨bd, hbd, hbdv⟩ := laws.boundPortData act
      have lf : view m c { s with local_forwards := o1 } =
          { view m c s with localForwards :=
            (view m c s).localForwards ++ [⟨m.bytes addr, u32 act⟩] } := by
        show { view m c s with localForwards := (orderedList o1).map (forward m) } = _
        rw [orderedList_of_holds hh1, List.map_append]
        rfl
      have zero : decide (u32 port = 0) = decide (port = 0#u32) := by simp only [u32_eq_zero]
      by_cases hz : port = 0#u32 ∧ want = true
      · refine ⟨true, bd, o1, ?_, wf', ?_⟩
        · simp [cl, ho1, hz, hbd]
        · rw [lf, zero, hbdv]
          simp [hz]
      · refine ⟨true, e, o1, ?_, wf', ?_⟩
        · simp [cl, ho1, hz, he]
        · rw [lf, zero, hev]
          have : (decide (port = 0#u32) && want) = false := by
            cases want <;> simp_all
          simp [this]

/-! ## The command -/

/-- RFC 4254 sections 4, 7.1: `answerGlobal` answers the oldest pending
global request, in order, with a reply only when one is wanted. Machine
limits (owner decision 1): the authenticated user's normalized name fits in
memory, and one more local listener can be addressed. -/
theorem answerGlobal_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world)
    (userFits : a.auth.accepted = true → Fits (c.normalizeUser a.auth.user))
    (forwardsFit : a.localForwards.length < Usize.max) (accepted : Bool) (allocated : Std.U32) :
    StepRefines bi wi ai m c (.AnswerGlobal accepted allocated)
      (.answerGlobal accepted (u32 allocated)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      ringList s.global_in = []) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.answerGlobal accepted (u32 allocated)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.answerGlobal accepted (u32 allocated) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case answerGlobal acc' al' live room pending =>
      simp only [SshSpec.Input.answerGlobal.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rcases h with h | h | h
      · simp only [view] at live; rw [h] at live; cases live
      · simp only [SshSpec.readyRoom, view, List.length_map] at room; exact h room
      · apply pending; simp [view, h]
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_global, hc]) rfl
      (no (Or.inl hc))
  have room_eq := ready_room_spec bi wi ai c s wf ag
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_global, hc, room_eq, room])
      rfl (no (Or.inr (Or.inl room)))
  have eta : ({ s with closed := false } : engine.Ssh B W A N M) = s := by
    cases s; simp_all
  have gwf : Holds s.global_in (ringList s.global_in) := wf.globalIn
  cases hq : ringList s.global_in with
  | nil =>
    rw [hq] at gwf
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_answer_global, hc, room_eq, room,
      pop_nil _ gwf, eta]) rfl (no (Or.inr (Or.inr hq)))
  | cons q tail =>
    rw [hq] at gwf
    obtain ⟨g', hpop, hg', glen⟩ := pop_spec s.global_in _ gwf
    simp only [List.head?_cons, List.tail_cons] at hpop hg'
    have wf1 : Wf { s with global_in := g' } :=
      { wf with globalIn := ringWf_of_holds hg', caps := wf.caps.keep rfl rfl rfl rfl rfl rfl glen rfl }
    have ff : (orderedList s.local_forwards).length < Usize.max := by
      simpa [view] using forwardsFit
    obtain ⟨okb, data, lf, hfr, wf2, spec⟩ := forward_result_spec bi wi ai m c
      { s with global_in := g' } wf1 laws userFits ff q accepted allocated
    have hcf : s.closed = false := by simpa using hc
    have hfr2 := hfr
    simp only [hcf] at hfr2
    have e1 : view m c { s with global_in := g' } =
        { view m c s with globalIn := tail.map (pendingGlobal m) } := by
      show { view m c s with globalIn := (ringList g').map (pendingGlobal m) } = _
      rw [ringList_of_holds hg']
    have e0 : (view m c s).globalIn = pendingGlobal m q :: tail.map (pendingGlobal m) := by
      simp [view, hq]
    have base : SshSpec.answerGlobal c (view m c s) accepted (u32 allocated) =
        { view m c { s with global_in := g', local_forwards := lf } with
          ready := (view m c s).ready ++ (if q.want_reply then
            [if okb then .requestSuccess (m.bytes data) else .requestFailure] else []) } := by
      unfold SshSpec.answerGlobal
      rw [e0]
      simp only []
      rw [← e1, spec]
      rfl
    have fits : (ringList s.ready).length < s.ready.slots.val.length := by
      have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
    cases hw : q.want_reply
    · refine taken (s' := { s with global_in := g', local_forwards := lf }) (obs := .None) r ?_ wf2
        rfl rfl ?_
      · simp [step.Ssh.step, step.Ssh.on_answer_global, hc, room_eq, room, hpop, hfr2, hw]
      have st := SshSpec.Transition.step _ (.answerGlobal accepted (u32 allocated)) _ valid
        (SshSpec.EngineStep.answerGlobal (view m c s) accepted (u32 allocated)
          (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room)
          (by rw [e0]; simp))
      have after : view m c { s with global_in := g', local_forwards := lf } =
          SshSpec.answerGlobal c (view m c s) accepted (u32 allocated) := by
        rw [base, hw]
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rfl
      rw [after]
      simpa [observation, SshSpec.observe] using st
    · let x : types.Msg B N := if okb then .RequestSuccess data else .RequestFailure
      obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.ready (ringList s.ready) wf.ready x fits
      have wf3 : Wf { s with global_in := g', local_forwards := lf, ready := r' } :=
        { wf2 with ready := ringWf_of_holds hheld,
                   caps := wf2.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl }
      refine taken (s' := { s with global_in := g', local_forwards := lf, ready := r' })
        (obs := .None) r ?_ wf3 rfl rfl ?_
      · cases hok : okb
        · have hx : x = .RequestFailure := by simp [x, hok]
          rw [hx] at hpush
          simp [step.Ssh.step, step.Ssh.on_answer_global, hc, room_eq, room, hpop, hfr2, hw, hok,
            hpush]
        · have hx : x = .RequestSuccess data := by simp [x, hok]
          rw [hx] at hpush
          simp [step.Ssh.step, step.Ssh.on_answer_global, hc, room_eq, room, hpop, hfr2, hw, hok,
            hpush]
      have st := SshSpec.Transition.step _ (.answerGlobal accepted (u32 allocated)) _ valid
        (SshSpec.EngineStep.answerGlobal (view m c s) accepted (u32 allocated)
          (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room)
          (by rw [e0]; simp))
      have after : view m c { s with global_in := g', local_forwards := lf, ready := r' } =
          SshSpec.answerGlobal c (view m c s) accepted (u32 allocated) := by
        rw [base, hw]
        have e2 : view m c { s with global_in := g', local_forwards := lf, ready := r' } =
            { view m c { s with global_in := g', local_forwards := lf } with
              ready := (ringList r').map (msg m) } := rfl
        rw [e2, ringList_of_holds hheld]
        cases hok : okb <;> simp [x, hok, msg, view]
      rw [after]
      simpa [observation, SshSpec.observe] using st

end SshRefines

#print axioms SshRefines.answerGlobal_refines
#print axioms SshRefines.forward_result_spec
