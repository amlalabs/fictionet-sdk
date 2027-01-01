module

public import StreamsProofs.Top.Pipe.RingAndCalls
import all FictionetInterfaceStreams.Groups.pipe_Pipe
import all FictionetInterfaceStreams.Groups.pipe_Ring

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_streams
open Machines.Streams

namespace Streams.Pipe

variable {N : Usize}

/-! ## The invariant every reached state keeps -/

/-- Both directions deliver, and either the stream was aborted or each ring
is its direction as the log says. -/
def Inv (p : pipe.Pipe N) (log : List (Side × Op)) : Prop :=
  (∀ e, Delivers log (side e) (side e).other) ∧
  (p.life = .Aborted ∨ (p.life = .Open ∧ ∀ e, Dir (ring p e) (side e) log))

theorem side_inj {e e' : pipe.End} (h : side e = side e') : e = e' := by
  cases e <;> cases e' <;> first | rfl | exact absurd h (by simp [side])

theorem Dir.quiet {r : pipe.Ring N} {w : Side} {log : List (Side × Op)} {x : Side × Op} (d : Dir r w log)
    (hs : sent (atEnd w [x]) = []) (hr : received (atEnd w.other [x]) = []) (hc : Op.close ∉ atEnd w [x]) :
    Dir r w (log ++ [x]) :=
  d.snoc d.wf (by rw [hs, hr]; simp) (by simp [hc])

theorem start_dir (p₀ : pipe.Pipe N) (h : pipe.Pipe.new N = ok p₀) :
    p₀.life = .Open ∧ ∀ e, Dir (ring p₀ e) (side e) [] := by
  simp [pipe.Pipe.new, pipe.Ring.new] at h
  subst h
  refine ⟨rfl, fun e => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩ <;> cases e <;> simp [ring, idx, content, Closed]

theorem inv_start (p₀ : pipe.Pipe N) (h : pipe.Pipe.new N = ok p₀) : Inv p₀ [] := by
  have hd : ∀ w r : Side, Delivers [] w r := fun w r =>
    ⟨fun pre o post e => by simp at e, fun pre post e => by simp at e, fun pre o post e => by simp at e⟩
  exact ⟨fun e => hd _ _, Or.inr (start_dir p₀ h)⟩

theorem inv_receive {p p' : pipe.Pipe N} {log : List (Side × Op)} {s : pipe.End} {a b : Slice U8}
    {n : U64} {now : fictionet_core.Time} (ih : Inv p log) (hrd : (inPlace N).readable p s = ok (a, b))
    (hc : (calls N).call p now s (.Receive n) = ok (.Taken, p')) :
    Inv p' (log ++ [(side s, .receive ((Streams.ready a b).take n.val))]) := by
  obtain ⟨hd, hl | ⟨hl, hdir⟩⟩ := ih
  · rw [call_gone p hl] at hc; simp at hc
  have hR : Dir (ring p (flip s)) (side s).other log := by
    have := hdir (flip s); rwa [side_flip] at this
  obtain ⟨a', b', hra, hab⟩ := ring_readable _ hR.wf
  rw [readable_eq p hl s, hra] at hrd
  simp only [ok.injEq, Prod.mk.injEq] at hrd
  obtain ⟨rfl, rfl⟩ := hrd
  have hready : Streams.ready a' b' = content (ring p (flip s)) := hab
  rw [hready]
  obtain ⟨res, r', hrc, hres⟩ := ring_receive _ hR.wf n
  rcases hres with ⟨rfl, hnle, hw', hcont, hwr⟩ | ⟨hne, rfl, -⟩
  swap
  · obtain ⟨er, rfl⟩ := Option.ne_none_iff_exists'.mp hne
    rw [call_eq p hl now s _ _ _ (serve_receive p s n _ _ hrc)] at hc
    simp at hc
  rw [call_eq p hl now s _ _ _ (serve_receive p s n _ _ hrc)] at hc
  simp only [ok.injEq, Prod.mk.injEq, true_and] at hc
  subst hc
  refine ⟨fun e => Delivers.snoc (hd e) ?_ ?_ ?_, Or.inr ⟨hl, fun e => ?_⟩⟩
  · intro o' hx
    simp only [Prod.mk.injEq, Op.receive.injEq] at hx
    obtain ⟨hs, ho⟩ := hx
    have he : side e = (side s).other := by rw [hs, other_other]
    rw [← hs, ← ho, he, hR.ready, other_other]
    exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)
  · intro hx; simp at hx
  · intro o' hx; simp at hx
  · by_cases he : e = flip s
    · subst he
      rw [ring_set_same, side_flip]
      apply hR.snoc hw'
      · simp [atEnd_single, other_other, ne_other, hcont]
      · simp [atEnd_single, ne_other, hwr]
    · have he' : e = s := by have := eq_flip_of_ne he; rwa [flip_flip] at this
      subst he'
      rw [ring_set_other p.rings (flip e) e (flip_ne e).symm _ _ p.life]
      apply (hdir e).quiet
      · simp [atEnd_single]
      · simp [atEnd_single, ne_other]
      · simp [atEnd_single]

theorem inv_send {p p₁ p' : pipe.Pipe N} {log : List (Side × Op)} {s : pipe.End} {room room' : Slice U8}
    {back : Option (Slice U8) → pipe.Pipe N} {n : U64} {x : Unit} {now : fictionet_core.Time}
    (ih : Inv p log) (hwm : (inPlace N).writable_front_mut p s = ok (some room, back))
    (hlen : room'.length = room.length) (hn : n.val ≤ room'.length) (hp₁ : p₁ = back (some room'))
    (hc : (calls N).call p₁ now s (.Send n x) = ok (.Taken, p')) :
    Inv p' (log ++ [(side s, .send (room'.val.take n.val))]) := by
  obtain ⟨hd, hl | ⟨hl, hdir⟩⟩ := ih
  · rw [writable_gone p hl] at hwm; simp at hwm
  have hS := hdir s
  obtain ⟨o, bk, hrw, hcase⟩ := ring_writable (ring p s) hS.wf
  rw [writable_eq p hl s o bk hrw] at hwm
  simp only [ok.injEq, Prod.mk.injEq] at hwm
  obtain ⟨rfl, rfl⟩ := hwm
  rcases hcase with ⟨hnone, -, -⟩ | ⟨rm, hrm, hrml, hlt, hprops⟩
  · simp at hnone
  simp only [Option.some.injEq] at hrm
  subst hrm
  obtain ⟨hst, hhe, hwrt, hoct⟩ := hprops room' hlen
  have hreset := reset_wf (ring p s) hS.wf
  obtain ⟨hwf1, hc1⟩ := content_write (reset (ring p s)) (bk (some room')) hreset hst
    (hhe.trans (reset_held _).symm) room'.val (by rw [← hrml]; exact hlen) (by rw [reset_octets]; exact hoct)
  subst hp₁
  beta_reduce at hc
  have hring1 : ring ({ rings := Std.Array.set p.rings (idx s) (bk (some room')), life := p.life } :
      pipe.Pipe N) s = bk (some room') := ring_set_same p.rings s _ _
  have hl1 : ({ rings := Std.Array.set p.rings (idx s) (bk (some room')), life := p.life } :
      pipe.Pipe N).life = .Open := hl
  obtain ⟨res, r2, hrs, hres⟩ := ring_send (bk (some room')) hwf1 n
  rw [← hring1] at hrs
  rcases hres with ⟨rfl, hopen, -, ho2, hs2, hh2, hw2⟩ | ⟨hne, rfl, -⟩
  swap
  · obtain ⟨er, rfl⟩ := Option.ne_none_iff_exists'.mp hne
    rw [call_eq _ hl1 now s _ _ _ (serve_send _ s n x _ _ hrs)] at hc
    simp at hc
  rw [call_eq _ hl1 now s _ _ _ (serve_send _ s n x _ _ hrs)] at hc
  simp only [ok.injEq, Prod.mk.injEq, true_and] at hc
  subst hc
  obtain ⟨hwf2, hc2⟩ := content_send (reset (ring p s)) (bk (some room')) r2 hreset hst
    (hhe.trans (reset_held _).symm) room'.val (by rw [← hrml]; exact hlen) (by rw [reset_octets]; exact hoct) n.val
    (by rw [← hrml]; rw [hlen] at hn; exact hn) ho2 hs2 hh2
  rw [reset_content _ hS.wf] at hc2
  refine ⟨fun e => Delivers.snoc (hd e) ?_ ?_ ?_, Or.inr ⟨hl, fun e => ?_⟩⟩
  · intro o' hx; simp at hx
  · intro hx; simp at hx
  · intro o' hx hcl
    simp only [Prod.mk.injEq, Op.send.injEq] at hx
    obtain ⟨hs, -⟩ := hx
    have he := side_inj hs
    subst he
    have := hS.closed.mpr hcl
    rw [← hwrt, hopen] at this
    exact absurd this (by simp)
  · by_cases he : e = s
    · subst he
      rw [ring_set_same]
      apply hS.snoc hwf2
      · simp [atEnd_single, ne_other, hc2]
      · simp [atEnd_single, hw2, hwrt]
    · rw [ring_set_other _ s e he _ _ p.life, ring_set_other p.rings s e he _ _ p.life]
      have he' := eq_flip_of_ne he
      subst he'
      apply (hdir (flip s)).quiet
      · simp [atEnd_single, side_flip, ne_other]
      · simp [atEnd_single, side_flip, other_other]
      · simp [atEnd_single, side_flip, ne_other]

theorem inv_close {p p' : pipe.Pipe N} {log : List (Side × Op)} {s : pipe.End} {now : fictionet_core.Time}
    (ih : Inv p log) (hc : (calls N).call p now s .Close = ok (.Taken, p')) :
    Inv p' (log ++ [(side s, .close)]) := by
  obtain ⟨hd, hl | ⟨hl, hdir⟩⟩ := ih
  · rw [call_gone p hl] at hc; simp at hc
  have hS := hdir s
  obtain ⟨res, r', hrc, hres⟩ := ring_close (ring p s)
  rcases hres with ⟨rfl, hopen, rfl⟩ | ⟨hne, rfl⟩
  swap
  · obtain ⟨er, rfl⟩ := Option.ne_none_iff_exists'.mp hne
    rw [call_eq p hl now s _ _ _ (serve_close p s _ _ hrc)] at hc
    simp at hc
  rw [call_eq p hl now s _ _ _ (serve_close p s _ _ hrc)] at hc
  simp only [ok.injEq, Prod.mk.injEq, true_and] at hc
  subst hc
  refine ⟨fun e => Delivers.snoc (hd e) ?_ ?_ ?_, Or.inr ⟨hl, fun e => ?_⟩⟩
  · intro o' hx; simp at hx
  · intro hx; simp at hx
  · intro o' hx; simp at hx
  · by_cases he : e = s
    · subst he
      rw [ring_set_same]
      apply hS.snoc
      · exact hS.wf
      · simp [atEnd_single, ne_other, content]
      · simp [atEnd_single]
    · rw [ring_set_other p.rings s e he _ _ p.life]
      have he' := eq_flip_of_ne he
      subst he'
      apply (hdir (flip s)).quiet
      · simp [atEnd_single, side_flip, ne_other]
      · simp [atEnd_single, side_flip, other_other]
      · simp [atEnd_single, side_flip, ne_other]

theorem inv_abort {p p' : pipe.Pipe N} {log : List (Side × Op)} {s : pipe.End} {now : fictionet_core.Time}
    (ih : Inv p log) (hc : (calls N).call p now s .Abort = ok (.Taken, p')) :
    Inv p' (log ++ [(side s, .abort)]) := by
  obtain ⟨hd, hl | ⟨hl, -⟩⟩ := ih
  · rw [call_gone p hl] at hc; simp at hc
  obtain ⟨p1, hs1, hl1⟩ := serve_abort p s
  rw [call_eq p hl now s _ _ _ hs1] at hc
  simp only [ok.injEq, Prod.mk.injEq, true_and] at hc
  subst hc
  refine ⟨fun e => Delivers.snoc (hd e) ?_ ?_ ?_, Or.inl hl1⟩
  · intro o' hx; simp at hx
  · intro hx; simp at hx
  · intro o' hx; simp at hx

theorem inv_ended {p : pipe.Pipe N} {log : List (Side × Op)} {s : pipe.End} {info : pipe.Status}
    {a b : Slice U8} (ih : Inv p log) (hst : (inPlace N).status p s = ok (some info)) (he : Ends info)
    (hrd : (inPlace N).readable p s = ok (a, b)) (hab : Streams.ready a b = []) :
    Inv p (log ++ [(side s, .ended)]) := by
  obtain ⟨hd, hl | ⟨hl, hdir⟩⟩ := ih
  · rw [status_gone p hl] at hst; simp at hst
  have hR : Dir (ring p (flip s)) (side s).other log := by
    have := hdir (flip s); rwa [side_flip] at this
  have hcl := status_ends p hl s info hst he
  obtain ⟨a', b', hra, hab'⟩ := ring_readable _ hR.wf
  rw [readable_eq p hl s, hra] at hrd
  simp only [ok.injEq, Prod.mk.injEq] at hrd
  obtain ⟨rfl, rfl⟩ := hrd
  have hempty : content (ring p (flip s)) = [] := by rw [← hab']; exact hab
  refine ⟨fun e => Delivers.snoc (hd e) ?_ ?_ ?_, Or.inr ⟨hl, fun e => ?_⟩⟩
  · intro o' hx; simp at hx
  · intro hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨hs, -⟩ := hx
    have he' : side e = (side s).other := by rw [hs, other_other]
    rw [← hs, he', hR.ready, other_other, hempty, List.append_nil]
    exact ⟨hR.closed.mp hcl, rfl⟩
  · intro o' hx; simp at hx
  · apply (hdir e).quiet
    · rw [atEnd_single]; split <;> simp
    · rw [atEnd_single]; split <;> simp
    · rw [atEnd_single]; split <;> simp

theorem untaken_same {p p' : pipe.Pipe N} {log : List (Side × Op)} (ih : Inv p log)
    {now : fictionet_core.Time} {s : pipe.End} {c : Call Unit} {r : Called (Call Unit) pipe.Error}
    (hc : (calls N).call p now s c = ok (r, p')) (hr : r ≠ .Taken) : p' = p := by
  obtain ⟨-, hl | ⟨hl, hdir⟩⟩ := ih
  · rw [call_gone p hl] at hc
    simp only [ok.injEq, Prod.mk.injEq] at hc
    exact hc.2.symm
  cases c with
  | Send n x =>
    obtain ⟨res, r', hrs, hres⟩ := ring_send (ring p s) (hdir s).wf n
    rw [call_eq p hl now s _ _ _ (serve_send p s n x _ _ hrs)] at hc
    simp only [ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨hr', rfl⟩ := hc
    rcases hres with ⟨rfl, -⟩ | ⟨-, rfl, -⟩
    · exact absurd hr'.symm hr
    · exact set_ring p s
  | Receive n =>
    obtain ⟨res, r', hrc, hres⟩ := ring_receive (ring p (flip s)) (hdir (flip s)).wf n
    rw [call_eq p hl now s _ _ _ (serve_receive p s n _ _ hrc)] at hc
    simp only [ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨hr', rfl⟩ := hc
    rcases hres with ⟨rfl, -⟩ | ⟨-, rfl, -⟩
    · exact absurd hr'.symm hr
    · exact set_ring p (flip s)
  | Close =>
    obtain ⟨res, r', hrc, hres⟩ := ring_close (ring p s)
    rw [call_eq p hl now s _ _ _ (serve_close p s _ _ hrc)] at hc
    simp only [ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨hr', rfl⟩ := hc
    rcases hres with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact absurd hr'.symm hr
    · exact set_ring p s
  | Abort =>
    obtain ⟨p1, hs1, -⟩ := serve_abort p s
    rw [call_eq p hl now s _ _ _ hs1] at hc
    simp only [ok.injEq, Prod.mk.injEq] at hc
    exact absurd hc.1.symm hr

theorem inv_write {p : pipe.Pipe N} {log : List (Side × Op)} {s : pipe.End} {o o' : Option (Slice U8)}
    {back : Option (Slice U8) → pipe.Pipe N} (ih : Inv p log)
    (hwm : (inPlace N).writable_front_mut p s = ok (o, back))
    (h1 : ∀ room, o = some room → ∃ room', o' = some room' ∧ room'.length = room.length)
    (h2 : o = none → o' = none) : Inv (back o') log := by
  obtain ⟨hd, hl | ⟨hl, hdir⟩⟩ := ih
  · rw [writable_gone p hl] at hwm
    simp only [ok.injEq, Prod.mk.injEq] at hwm
    obtain ⟨-, rfl⟩ := hwm
    exact ⟨hd, Or.inl hl⟩
  have hS := hdir s
  obtain ⟨o0, bk, hrw, hcase⟩ := ring_writable (ring p s) hS.wf
  rw [writable_eq p hl s o0 bk hrw] at hwm
  simp only [ok.injEq, Prod.mk.injEq] at hwm
  obtain ⟨rfl, rfl⟩ := hwm
  have hnew : Dir (bk o') (side s) log := by
    rcases hcase with ⟨rfl, -, hb⟩ | ⟨rm, rfl, hrml, -, hprops⟩
    · rw [h2 rfl, hb]
      exact hS.same (reset_wf _ hS.wf) (reset_content _ hS.wf) (reset_writing _)
    · obtain ⟨rm', rfl, hlen⟩ := h1 rm rfl
      obtain ⟨hst, hhe, hwrt, hoct⟩ := hprops rm' hlen
      obtain ⟨hwf1, hc1⟩ := content_write (reset (ring p s)) (bk (some rm')) (reset_wf _ hS.wf) hst
        (hhe.trans (reset_held _).symm) rm'.val (by rw [← hrml]; exact hlen) (by rw [reset_octets]; exact hoct)
      exact hS.same hwf1 (hc1.trans (reset_content _ hS.wf)) hwrt
  refine ⟨hd, Or.inr ⟨hl, fun e => ?_⟩⟩
  by_cases he : e = s
  · subst he
    rw [ring_set_same]
    exact hnew
  · rw [ring_set_other p.rings s e he _ _ p.life]
    exact hdir e

theorem inv_reached {p₀ : pipe.Pipe N} (h₀ : pipe.Pipe.new N = ok p₀) {p : pipe.Pipe N}
    {log : List (Side × Op)} (hr : Reached (inPlace N) (calls N) side Ends p₀ p log) : Inv p log := by
  induction hr with
  | start => exact inv_start p₀ h₀
  | receive _ hrd _ hc ih => exact inv_receive ih hrd hc
  | send _ hwm hlen hn hp₁ hc ih => exact inv_send ih hwm hlen hn hp₁ hc
  | close _ hc ih => exact inv_close ih hc
  | abort _ hc ih => exact inv_abort ih hc
  | ended _ hst he hrd hab ih => exact inv_ended ih hst he hrd hab
  | untaken _ hc hr ih => rw [untaken_same ih hc hr]; exact ih
  | write _ hwm h1 h2 ih => exact inv_write ih hwm h1 h2
  | set _ hs ih => rw [set_same _ _ _ _ _ _ hs]; exact ih
  | status _ hs ih => rw [status_same _ _ _ _ _ hs]; exact ih

/-! ## Runs from a new pipe -/

theorem dir_nil {r : pipe.Ring N} {w : Side} (d : Dir r w []) :
    content r = [] ∧ r.held.val = 0 ∧ r.writing = .Open := by
  have h1 : content r = [] := by simpa using d.ready.symm
  refine ⟨h1, ?_, ?_⟩
  · have := content_length r d.wf
    rw [h1] at this
    simp at this
    omega
  · cases hw : r.writing
    · rfl
    · have := d.closed.mp hw
      simp [Closed] at this

/-- In a new pipe of four octets, end `A` writes `w` in the free room and
SENDs its first `n` octets. -/
theorem first_send (p₀ : pipe.Pipe 4#usize) (h₀ : pipe.Pipe.new 4#usize = ok p₀) (w : Slice U8)
    (hw : w.length = 4) (n : U64) (hn : n.val ≤ 4) (now : fictionet_core.Time) :
    ∃ (rm : Slice U8) (back : Option (Slice U8) → pipe.Pipe 4#usize) (p' : pipe.Pipe 4#usize),
      (inPlace 4#usize).writable_front_mut p₀ .A = ok (some rm, back) ∧ rm.length = 4 ∧
      (calls 4#usize).call (back (some w)) now .A (.Send n ()) = ok (.Taken, p') ∧
      p'.life = .Open ∧ WF (ring p' .A) ∧ content (ring p' .A) = w.val.take n.val := by
  obtain ⟨hl, hdir⟩ := start_dir p₀ h₀
  obtain ⟨hc0, hh0, hw0⟩ := dir_nil (hdir .A)
  have hwf := (hdir .A).wf
  obtain ⟨o, bk, hrw, hcase⟩ := ring_writable (ring p₀ .A) hwf
  have hroom : room (reset (ring p₀ .A)) = 4 := by
    simp [room, reset, hh0]
  rcases hcase with ⟨-, hge, -⟩ | ⟨rm, rfl, hrml, -, hprops⟩
  · simp [hh0] at hge
  have hlen : w.val.length = rm.val.length := by rw [hrml, hroom]; exact hw
  obtain ⟨hst, hhe, hwrt, hoct⟩ := hprops w hlen
  have hreset := reset_wf (ring p₀ .A) hwf
  have hoct' : (bk (some w)).octets.val = (reset (ring p₀ .A)).octets.val.setSlice! (tail (reset (ring p₀ .A))) w.val := by
    rw [reset_octets]; exact hoct
  have hheld : (bk (some w)).held = (reset (ring p₀ .A)).held := hhe.trans (reset_held _).symm
  obtain ⟨hwf1, -⟩ := content_write (reset (ring p₀ .A)) (bk (some w)) hreset hst hheld w.val
    (by rw [hlen, hrml]) hoct'
  have hroom1 : room (bk (some w)) = room (reset (ring p₀ .A)) := by
    simp only [room, hst, hhe, reset_held]
  obtain ⟨res, r2, hrs, hres⟩ := ring_send (bk (some w)) hwf1 n
  rcases hres with ⟨rfl, -, -, ho2, hs2, hh2, -⟩ | ⟨-, -, hnot⟩
  swap
  · exfalso
    apply hnot
    refine ⟨by rw [hwrt, hw0], by rw [hhe, hh0]; simp, by rw [hroom1, hroom]; exact hn⟩
  obtain ⟨hwf2, hc2⟩ := content_send (reset (ring p₀ .A)) (bk (some w)) r2 hreset hst hheld w.val
    (by rw [hlen, hrml]) hoct' n.val (by rw [hroom]; exact hn) ho2 hs2 hh2
  rw [reset_content _ hwf, hc0, List.nil_append] at hc2
  have hring1 : ring ({ rings := Std.Array.set p₀.rings (idx .A) (bk (some w)), life := p₀.life } :
      pipe.Pipe 4#usize) .A = bk (some w) := ring_set_same p₀.rings .A _ _
  have hl1 : ({ rings := Std.Array.set p₀.rings (idx .A) (bk (some w)), life := p₀.life } :
      pipe.Pipe 4#usize).life = .Open := hl
  rw [← hring1] at hrs
  refine ⟨rm, _, pipe.Pipe.mk (Std.Array.set (Std.Array.set p₀.rings (idx .A) (bk (some w))) (idx .A) r2)
    p₀.life, writable_eq p₀ hl .A _ bk hrw, hrml.trans hroom,
    call_eq _ hl1 now .A _ _ _ (serve_send _ .A n () _ _ hrs), hl, ?_, ?_⟩
  · rw [ring_set_same]; exact hwf2
  · rw [ring_set_same]; exact hc2

/-- RECEIVE of `n` ready octets is taken. -/
theorem receive_ok (p : pipe.Pipe N) (hl : p.life = .Open) (s : pipe.End) (hw : WF (ring p (flip s)))
    (n : U64) (hn : n.val ≤ (content (ring p (flip s))).length) (now : fictionet_core.Time) :
    ∃ a b p', (inPlace N).readable p s = ok (a, b) ∧ Streams.ready a b = content (ring p (flip s)) ∧
      (calls N).call p now s (.Receive n) = ok (.Taken, p') := by
  obtain ⟨a, b, hra, hab⟩ := ring_readable _ hw
  obtain ⟨res, r', hrc, hres⟩ := ring_receive _ hw n
  rcases hres with ⟨rfl, -⟩ | ⟨-, -, hlt⟩
  · exact ⟨a, b, _, by rw [readable_eq p hl s, hra], hab, call_eq p hl now s _ _ _ (serve_receive p s n _ _ hrc)⟩
  · rw [content_length _ hw] at hn; omega

/-- The pipe keeps the stream promises in every state its users reach. -/
theorem pipe_keeps (N : Usize) (p₀ : pipe.Pipe N) (h : pipe.Pipe.new N = ok p₀) :
    Keeps (Reached (inPlace N) (calls N) side Ends p₀) := by
  intro p log hr
  obtain ⟨hd, -⟩ := inv_reached h hr
  exact ⟨hd .A, hd .B⟩

/-- A run of a pipe of four octets: end `A` writes `GET` in the free room and
SENDs it, end `B` reads it and RECEIVEs it. -/
theorem pipe_run :
    ∃ p₀, pipe.Pipe.new 4#usize = ok p₀ ∧ ∃ p log,
      Reached (inPlace 4#usize) (calls 4#usize) side Ends p₀ p log ∧
      sent (atEnd .a log) = [71#u8, 69#u8, 84#u8] ∧
      received (atEnd .b log) = [71#u8, 69#u8, 84#u8] := by
  obtain ⟨p₀, h₀⟩ : ∃ p₀, pipe.Pipe.new 4#usize = ok p₀ := by simp [pipe.Pipe.new, pipe.Ring.new]
  refine ⟨p₀, h₀, ?_⟩
  let w : Slice U8 := Slice.from [71#u8, 69#u8, 84#u8, 0#u8] (by scalar_tac)
  have hw : w.length = 4 := by simp [w]
  obtain ⟨room, back, p', hwm, hroom, hc, hl', hwf', hct'⟩ := first_send p₀ h₀ w hw 3#u64 (by simp) ⟨0#u64⟩
  have hct : content (ring p' (flip .B)) = [71#u8, 69#u8, 84#u8] := by
    rw [show flip .B = .A from rfl, hct']; simp [w]
  obtain ⟨a, b, p'', hrd, hab, hc2⟩ := receive_ok p' hl' .B hwf' 3#u64 (by rw [hct]; simp) ⟨0#u64⟩
  refine ⟨p'', _, Reached.receive (Reached.send Reached.start hwm (by rw [hw, hroom]) (by simp [hw]) rfl hc)
    hrd (by rw [hab, hct]; simp) hc2, ?_, ?_⟩
  · simp [atEnd, sent, w, side]
  · simp [atEnd, received, hab, hct, side]

/-- A pipe whose RECEIVE frees nothing. -/
def brokenCalls (N : Usize) : Calls (pipe.Pipe N) pipe.End Unit Unit pipe.Status pipe.Error :=
  { calls N with
    call := fun p now s c => match c with
      | .Receive _ => ok (.Taken, p)
      | c => (calls N).call p now s c }

/-- It hands the same octets twice: it keeps no promise. -/
theorem broken_keeps_not (p₀ : pipe.Pipe 4#usize) (h : pipe.Pipe.new 4#usize = ok p₀) :
    ¬ Keeps (Reached (inPlace 4#usize) (brokenCalls 4#usize) side Ends p₀) := by
  intro hk
  let w : Slice U8 := Slice.from [1#u8, 2#u8, 0#u8, 0#u8] (by scalar_tac)
  have hw : w.length = 4 := by simp [w]
  obtain ⟨room, back, p', hwm, hroom, hc, hl', hwf', hct'⟩ := first_send p₀ h w hw 2#u64 (by simp) ⟨0#u64⟩
  have hct : content (ring p' (flip .B)) = [1#u8, 2#u8] := by
    rw [show flip .B = .A from rfl, hct']; simp [w]
  obtain ⟨a, b, hra, hab⟩ := ring_readable _ hwf'
  have hrd : (inPlace 4#usize).readable p' .B = ok (a, b) := by rw [readable_eq p' hl' .B]; exact hra
  have hready : Streams.ready a b = [1#u8, 2#u8] := hab.trans hct
  have hrc : (brokenCalls 4#usize).call p' ⟨0#u64⟩ .B (.Receive 1#u64) = ok (.Taken, p') := rfl
  have r1 := Reached.send (cs := brokenCalls 4#usize) (ip := inPlace 4#usize) (side := side) (Ends := Ends)
    (now := ⟨0#u64⟩) Reached.start hwm (by rw [hw, hroom]) (by simp [hw]) rfl hc
  have r2 := Reached.receive (now := ⟨0#u64⟩) r1 hrd (by rw [hready]; simp) hrc
  have r3 := Reached.receive (now := ⟨0#u64⟩) r2 hrd (by rw [hready]; simp) hrc
  have hd := (hk _ _ r3).1
  have := hd.inOrder _ _ [] rfl
  rw [hready] at this
  simp [atEnd, received, sent, w, side] at this

/-! ## After CLOSE or ABORT nothing more is sent

A SEND the pipe refuses, or answers that the stream is gone, comes only after
its end's CLOSE or some end's ABORT; after either, no SEND of that end is
taken. -/

/-- The life after a call the pipe took: it was open, and only ABORT ends it. -/
theorem life_taken {p p' : pipe.Pipe N} {log : List (Side × Op)} (ih : Inv p log)
    {now : fictionet_core.Time} {s : pipe.End} {c : Call Unit}
    (hc : (calls N).call p now s c = ok (.Taken, p')) :
    p.life = .Open ∧ (c = .Abort → p'.life = .Aborted) ∧ (c ≠ .Abort → p'.life = .Open) := by
  obtain ⟨-, hl | ⟨hl, hdir⟩⟩ := ih
  · rw [call_gone p hl] at hc
    simp at hc
  refine ⟨hl, ?_⟩
  cases c with
  | Send n x =>
    obtain ⟨res, r', hrs, -⟩ := ring_send (ring p s) (hdir s).wf n
    rw [call_eq p hl now s _ _ _ (serve_send p s n x _ _ hrs)] at hc
    simp only [ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact ⟨(fun h => nomatch h), fun _ => hl⟩
  | Receive n =>
    obtain ⟨res, r', hrc, -⟩ := ring_receive (ring p (flip s)) (hdir (flip s)).wf n
    rw [call_eq p hl now s _ _ _ (serve_receive p s n _ _ hrc)] at hc
    simp only [ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact ⟨(fun h => nomatch h), fun _ => hl⟩
  | Close =>
    obtain ⟨res, r', hrc, -⟩ := ring_close (ring p s)
    rw [call_eq p hl now s _ _ _ (serve_close p s _ _ hrc)] at hc
    simp only [ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact ⟨(fun h => nomatch h), fun _ => hl⟩
  | Abort =>
    obtain ⟨p1, hs1, hl1⟩ := serve_abort p s
    rw [call_eq p hl now s _ _ _ hs1] at hc
    simp only [ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact ⟨fun _ => hl1, fun h => absurd rfl h⟩

/-- Writing in the free room leaves the pipe's life as it was. -/
theorem life_write {p : pipe.Pipe N} {log : List (Side × Op)} (ih : Inv p log) {s : pipe.End}
    {o : Option (Slice U8)} {back : Option (Slice U8) → pipe.Pipe N}
    (hwm : (inPlace N).writable_front_mut p s = ok (o, back)) (o' : Option (Slice U8)) :
    (back o').life = p.life := by
  obtain ⟨-, hl | ⟨hl, hdir⟩⟩ := ih
  · rw [writable_gone p hl] at hwm
    simp only [ok.injEq, Prod.mk.injEq] at hwm
    obtain ⟨-, rfl⟩ := hwm
    rfl
  obtain ⟨o0, bk, hrw, -⟩ := ring_writable (ring p s) (hdir s).wf
  rw [writable_eq p hl s o0 bk hrw] at hwm
  simp only [ok.injEq, Prod.mk.injEq] at hwm
  obtain ⟨-, rfl⟩ := hwm
  rfl

/-- No SEND follows an ABORT in the log. -/
def AbortLog (log : List (Side × Op)) : Prop :=
  ∀ pre post, log = pre ++ post → (∃ y, (y, Op.abort) ∈ pre) → ∀ e o, (e, Op.send o) ∉ post

theorem AbortLog.snoc {log : List (Side × Op)} {x : Side × Op} (h : AbortLog log)
    (hx : (∃ y, (y, Op.abort) ∈ log) → ∀ e o, x ≠ (e, Op.send o)) : AbortLog (log ++ [x]) := by
  intro pre post e ha e' o hm
  rcases List.append_eq_append_iff.mp e with ⟨a', rfl, hb⟩ | ⟨c', rfl, rfl⟩
  · -- `post` is a suffix of `[x]`.
    obtain ⟨y, hy⟩ := ha
    rcases a' with _ | ⟨z, a'⟩
    · simp only [List.nil_append] at hb
      subst hb
      simp only [List.mem_singleton] at hm
      exact hx ⟨y, by simpa using hy⟩ e' o hm.symm
    · have hl := congrArg List.length hb
      simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at hl
      have : post = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp at hm
  · rcases List.mem_append.mp hm with hm | hm
    · exact h pre c' rfl ha e' o hm
    · simp only [List.mem_singleton] at hm
      exact hx (by obtain ⟨y, hy⟩ := ha; exact ⟨y, by simp [hy]⟩) e' o hm.symm

/-- In every reached state the pipe is gone exactly when some end's ABORT was
taken, and no SEND is taken after an ABORT. -/
theorem abort_reached {p₀ : pipe.Pipe N} (h₀ : pipe.Pipe.new N = ok p₀) {p : pipe.Pipe N}
    {log : List (Side × Op)} (hr : Reached (inPlace N) (calls N) side Ends p₀ p log) :
    (p.life = .Aborted ↔ ∃ y, (y, Op.abort) ∈ log) ∧ AbortLog log := by
  -- With the pipe open, no ABORT is in the log.
  have quiet : ∀ {q : pipe.Pipe N} {l : List (Side × Op)},
      ((q.life = .Aborted ↔ ∃ y, (y, Op.abort) ∈ l) ∧ AbortLog l) → q.life = .Open →
      ∀ x : Side × Op, (∀ y, x ≠ (y, .abort)) → ∀ {q' : pipe.Pipe N}, q'.life = .Open →
      (q'.life = .Aborted ↔ ∃ y, (y, Op.abort) ∈ l ++ [x]) ∧ AbortLog (l ++ [x]) := by
    intro q l ih hl x hx q' hl'
    have hno : ¬ ∃ y, (y, Op.abort) ∈ l := fun h => by
      have := ih.1.mpr h
      rw [hl] at this
      cases this
    refine ⟨?_, ih.2.snoc fun h => absurd h hno⟩
    rw [hl']
    simp only [reduceCtorEq, false_iff, not_exists, List.mem_append, List.mem_singleton, not_or]
    intro y
    exact ⟨fun h => hno ⟨y, h⟩, fun h => hx y h.symm⟩
  induction hr with
  | start =>
    obtain ⟨hl, -⟩ := start_dir p₀ h₀
    refine ⟨by simp [hl], fun pre post e ha => ?_⟩
    obtain ⟨y, hy⟩ := ha
    simp [List.append_eq_nil_iff.mp e.symm] at hy
  | receive hr' _ _ hc ih =>
    obtain ⟨hl, -, hl'⟩ := life_taken (inv_reached h₀ hr') hc
    exact quiet ih hl _ (by simp) (hl' (by simp))
  | send hr' hwm hlen _ hp₁ hc ih =>
    have hI := inv_reached h₀ hr'
    rw [hp₁] at hc
    have hI' := inv_write hI hwm (fun rm hrm => by cases hrm; exact ⟨_, rfl, hlen⟩) (by simp)
    obtain ⟨hl₁, -, hl'⟩ := life_taken hI' hc
    have hl := (life_write hI hwm _).symm.trans hl₁
    exact quiet ih hl _ (by simp) (hl' (by simp))
  | close hr' hc ih =>
    obtain ⟨hl, -, hl'⟩ := life_taken (inv_reached h₀ hr') hc
    exact quiet ih hl _ (by simp) (hl' (by simp))
  | abort hr' hc ih =>
    obtain ⟨-, hl', -⟩ := life_taken (inv_reached h₀ hr') hc
    refine ⟨by simp [hl' rfl], ih.2.snoc fun _ e o h => by cases h⟩
  | ended hr' _ _ _ _ ih =>
    rename_i p _ _ _ _ _ _
    refine ⟨?_, ih.2.snoc fun _ e o h => by cases h⟩
    rw [ih.1]
    simp
  | untaken hr' hc hne ih =>
    rw [untaken_same (inv_reached h₀ hr') hc hne]
    exact ih
  | write hr' hwm _ _ ih =>
    rw [life_write (inv_reached h₀ hr') hwm]
    exact ih
  | set _ hs ih => rw [set_same _ _ _ _ _ _ hs]; exact ih
  | status _ hs ih => rw [status_same _ _ _ _ _ hs]; exact ih

/-- After its CLOSE, an end sends nothing. -/
theorem sent_after_close {w r : Side} {L M : List (Side × Op)} (d : Delivers (L ++ M) w r)
    (hc : Closed (atEnd w L)) : sent (atEnd w M) = [] := by
  induction M generalizing L with
  | nil => rfl
  | cons x M ih =>
    have d' : Delivers ((L ++ [x]) ++ M) w r := by simpa using d
    have hc' : Closed (atEnd w (L ++ [x])) := by
      simp only [Closed, atEnd_append, List.mem_append]; exact Or.inl hc
    have := ih d' hc'
    obtain ⟨e, op⟩ := x
    have hx : atEnd w ((e, op) :: M) = atEnd w [(e, op)] ++ atEnd w M := by
      rw [← atEnd_append]; rfl
    rw [hx, sent_append, this, List.append_nil, atEnd_single]
    split
    · rename_i he
      subst he
      cases op with
      | send o => simpa using d.closed L o M rfl hc
      | _ => rfl
    · rfl

/-- After an ABORT, no end sends anything. -/
theorem sent_after_abort {L M : List (Side × Op)} (h : AbortLog (L ++ M))
    (ha : ∃ y, (y, Op.abort) ∈ L) (w : Side) : sent (atEnd w M) = [] := by
  simp only [sent, List.flatMap_eq_nil_iff]
  intro op hop
  simp only [atEnd, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hop
  obtain ⟨⟨e, op'⟩, hm, -, rfl⟩ := hop
  cases op' with
  | send o => exact absurd hm (h L M rfl ha e o)
  | _ => rfl

/-- An end is stopped: it gave CLOSE, or some end gave ABORT. -/
theorem stopped_sent {p₀ : pipe.Pipe N} (h₀ : pipe.Pipe.new N = ok p₀) {p : pipe.Pipe N}
    {L M : List (Side × Op)} (hr : Reached (inPlace N) (calls N) side Ends p₀ p (L ++ M))
    {e : pipe.End} (hs : Closed (atEnd (side e) L) ∨ ∃ y, (y, Op.abort) ∈ L) :
    sent (atEnd (side e) M) = [] := by
  rcases hs with hc | ha
  · exact sent_after_close ((inv_reached h₀ hr).1 e) hc
  · exact sent_after_abort (abort_reached h₀ hr).2 ha _

/-- A SEND of at most the free room the pipe showed is refused, or answered
gone, only after its end's CLOSE or some end's ABORT. -/
theorem refused_stopped {p₀ : pipe.Pipe N} (h₀ : pipe.Pipe.new N = ok p₀) {q₀ : pipe.Pipe N}
    {log : List (Side × Op)} (hr : Reached (inPlace N) (calls N) side Ends p₀ q₀ log)
    {s : pipe.End} {fr fr' : Slice U8} {back : Option (Slice U8) → pipe.Pipe N}
    (hw : (inPlace N).writable_front_mut q₀ s = ok (some fr, back))
    (hlen : fr'.length = fr.length) {n : U64} (hn : n.val ≤ fr'.length)
    {now : fictionet_core.Time} {x : Unit} {c : Called (Call Unit) pipe.Error} {q' : pipe.Pipe N}
    (hc : (calls N).call (back (some fr')) now s (.Send n x) = ok (c, q'))
    (hrg : (∃ e, c = .Refused e) ∨ (∃ e, c = .Gone e)) :
    Closed (atEnd (side s) log) ∨ ∃ y, (y, Op.abort) ∈ log := by
  obtain ⟨-, hl | ⟨hl, hdir⟩⟩ := inv_reached h₀ hr
  · exact Or.inr ((abort_reached h₀ hr).1.mp hl)
  refine Or.inl ?_
  have hS := hdir s
  obtain ⟨o0, bk, hrw, hcase⟩ := ring_writable (ring q₀ s) hS.wf
  rw [writable_eq q₀ hl s o0 bk hrw] at hw
  simp only [ok.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  rcases hcase with ⟨h0, -⟩ | ⟨rm, hrm, hrml, hheld, hprops⟩
  · cases h0
  cases hrm
  obtain ⟨hst, hhe, hwrt, hoct⟩ := hprops fr' (by simpa [Slice.length] using hlen)
  have hreset := reset_wf (ring q₀ s) hS.wf
  have hoct' : (bk (some fr')).octets.val =
      (reset (ring q₀ s)).octets.val.setSlice! (tail (reset (ring q₀ s))) fr'.val := by
    rw [reset_octets]; exact hoct
  have hheld' : (bk (some fr')).held = (reset (ring q₀ s)).held := hhe.trans (reset_held _).symm
  obtain ⟨hwf1, -⟩ := content_write (reset (ring q₀ s)) (bk (some fr')) hreset hst hheld' fr'.val
    (by rw [← hrml]; simpa [Slice.length] using hlen) hoct'
  have hroom1 : room (bk (some fr')) = room (reset (ring q₀ s)) := by
    simp only [room, hst, hhe, reset_held]
  -- The pipe after the write in the free room.
  let q : pipe.Pipe N := { rings := Std.Array.set q₀.rings (idx s) (bk (some fr')), life := q₀.life }
  have hq : ring q s = bk (some fr') := ring_set_same q₀.rings s _ _
  have hlq : q.life = .Open := hl
  obtain ⟨res, r2, hrs, hres⟩ := ring_send (ring q s) (by rw [hq]; exact hwf1) n
  rw [call_eq q hlq now s _ _ _ (serve_send q s n x _ _ hrs)] at hc
  simp only [ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨hcr, -⟩ := hc
  rcases hres with ⟨rfl, -⟩ | ⟨-, -, hnot⟩
  · rcases hrg with ⟨e, he⟩ | ⟨e, he⟩ <;> rw [he] at hcr <;> cases hcr
  -- The SEND fit the room and the ring had room: it was refused for the CLOSE.
  rw [hq] at hnot
  have hwr : (bk (some fr')).writing = .Closed := by
    cases hb : (bk (some fr')).writing
    · exfalso
      apply hnot
      refine ⟨hb, by rw [hhe]; rw [reset_held] at hheld; exact hheld, ?_⟩
      rw [hroom1]
      have : fr'.val.length = fr.val.length := by simpa [Slice.length] using hlen
      simp only [Slice.length] at hn
      omega
    · rfl
  rw [hwrt] at hwr
  exact hS.closed.mp hwr

end Streams.Pipe

#print axioms Streams.Pipe.pipe_keeps
#print axioms Streams.Pipe.pipe_run
#print axioms Streams.Pipe.broken_keeps_not
#print axioms Streams.Pipe.stopped_sent
#print axioms Streams.Pipe.refused_stopped
