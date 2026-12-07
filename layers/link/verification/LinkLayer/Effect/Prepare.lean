import FictionetLayerLink

/-! # `Link::prepare` (the `Layer` impl), the one place proofs read it

`prepare` advances the clock (`Link::advance`), runs the timers when they are
due, prunes the owed frames when there are any, and then answers the header
of the next frame: an owed frame that is ready, else an ND frame when the
timers are due, else an ARP request when one is due, else nothing.

`PrepareRun` has one constructor per answer. Each states the calls the run
makes with the other translated functions, never the body's own `let`s or
`if`s. The clock-and-timers prefix every answer shares is `PrepareSettle`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The timers step of `prepare`: `discovery::Link::timers` when the link is
due (`now >= due`), else nothing. -/
inductive PrepareTimers (s1 : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU → Prop
  | due {s2 : Link M A N O N6 R6 D6 Ow OU} :
      s1.now >= s1.due →
      discovery.Link.timers mem s1 s1.now = ok s2 →
      PrepareTimers s1 s2
  | early :
      ¬ (s1.now >= s1.due) →
      PrepareTimers s1 s1

/-- The prune step of `prepare`: `discovery::Link::prune_owed` when frames
are owed, else nothing. -/
inductive PreparePrune (s2 : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Link M A N O N6 R6 D6 Ow OU → Prop
  | owed {s3 : Link M A N O N6 R6 D6 Ow OU} :
      s2.owed_len > 0#usize →
      discovery.Link.prune_owed mem s2 now = ok s3 →
      PreparePrune s2 now s3
  | empty :
      ¬ (s2.owed_len > 0#usize) →
      PreparePrune s2 now s2

/-- The prefix every answer of `prepare` shares: the clock (`s1`), the timers
(`s2`), the prune (`s3`) and the first owed frame that is not ready (`ready`). -/
structure PrepareSettle (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (s1 s2 s3 : Link M A N O N6 R6 D6 Ow OU) (ready : Usize) : Prop where
  advance : Link.advance mem s now = ok s1
  timers : PrepareTimers mem s1 s2
  prune : PreparePrune mem s2 s1.now s3
  ready : discovery.Link.ready_owed_offset mem s3 = ok ready

/-- The ARP step that ends `prepare` when no owed or ND frame is ready: an
ARP request (`Link::request_header`) when one is due at `now`, else nothing. -/
inductive PrepareArp (now : U64) (t : Link M A N O N6 R6 D6 Ow OU) :
    Option (fictionet_core.layer.Header fictionet_interface_frames.Device) →
      Link M A N O N6 R6 D6 Ow OU → Prop
  | quiet :
      now < t.arp_due →
      PrepareArp now t none t
  | request {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
      {s' : Link M A N O N6 R6 D6 Ow OU} :
      ¬ (now < t.arp_due) →
      Link.request_header mem t = ok (header, s') →
      PrepareArp now t header s'

/-- The effect relation of `Link::prepare`: one constructor per answer. -/
inductive PrepareRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Option (fictionet_core.layer.Header fictionet_interface_frames.Device) →
      Link M A N O N6 R6 D6 Ow OU → Prop
  /-- An owed frame is ready: its header, from the owed ring. -/
  | owed {s1 s2 s3 : Link M A N O N6 R6 D6 Ow OU} {ready idx len : Usize} {slice : Slice Owed} {o : Owed} :
      PrepareSettle mem s now s1 s2 s3 ready →
      ready ≠ s3.owed_len →
      mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s3.owed = ok slice →
      ring_at s3.owed_start ready (Slice.len slice) = ok idx →
      Slice.index_usize slice idx = ok o →
      Link.owed_len_of mem o = ok len →
      PrepareRun s now (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device)) s3
  /-- The timers are due and ND has a frame of `len > 0` octets. -/
  | nd {s1 s2 s3 : Link M A N O N6 R6 D6 Ow OU} {ready len : Usize} :
      PrepareSettle mem s now s1 s2 s3 ready →
      ready = s3.owed_len →
      s1.now >= s3.due →
      discovery.Link.nd_ready_len mem s3 s1.now = ok len →
      len > 0#usize →
      PrepareRun s now (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device)) s3
  /-- The timers are due and ND has no frame: the next deadline is stored and
  the ARP step answers. -/
  | due {s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} {ready len : Usize} {due : U64}
      {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} :
      PrepareSettle mem s now s1 s2 s3 ready →
      ready = s3.owed_len →
      s1.now >= s3.due →
      discovery.Link.nd_ready_len mem s3 s1.now = ok len →
      ¬ (len > 0#usize) →
      discovery.Link.next_due mem s3 = ok due →
      PrepareArp mem s1.now { s3 with due := due } header s' →
      PrepareRun s now header s'
  /-- The timers are not due: the ARP step answers. -/
  | idle {s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} {ready : Usize}
      {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} :
      PrepareSettle mem s now s1 s2 s3 ready →
      ready = s3.owed_len →
      ¬ (s1.now >= s3.due) →
      PrepareArp mem s1.now s3 header s' →
      PrepareRun s now header s'

private theorem bind_ok_elim {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

theorem timers_of_ite {s1 s2 : Link M A N O N6 R6 D6 Ow OU}
    (h : (if s1.now >= s1.due then discovery.Link.timers mem s1 s1.now else ok s1) = ok s2) :
    PrepareTimers mem s1 s2 := by
  by_cases hdue : s1.now >= s1.due
  · simp only [eq_true hdue, ↓reduceIte] at h
    exact .due hdue h
  · simp only [eq_false hdue, ↓reduceIte, ok.injEq] at h
    subst h
    exact .early hdue

private theorem ite_of_timers {s1 s2 : Link M A N O N6 R6 D6 Ow OU} (h : PrepareTimers mem s1 s2) :
    (if s1.now >= s1.due then discovery.Link.timers mem s1 s1.now else ok s1) = ok s2 := by
  cases h with
  | due hdue run => simp only [eq_true hdue, ↓reduceIte]; exact run
  | early hdue => simp only [eq_false hdue, ↓reduceIte]

theorem prune_of_ite {s2 s3 : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (h : (if s2.owed_len > 0#usize then discovery.Link.prune_owed mem s2 now else ok s2) = ok s3) :
    PreparePrune mem s2 now s3 := by
  by_cases howed : s2.owed_len > 0#usize
  · simp only [eq_true howed, ↓reduceIte] at h
    exact .owed howed h
  · simp only [eq_false howed, ↓reduceIte, ok.injEq] at h
    subst h
    exact .empty howed

private theorem ite_of_prune {s2 s3 : Link M A N O N6 R6 D6 Ow OU} {now : U64} (h : PreparePrune mem s2 now s3) :
    (if s2.owed_len > 0#usize then discovery.Link.prune_owed mem s2 now else ok s2) = ok s3 := by
  cases h with
  | owed howed run => simp only [eq_true howed, ↓reduceIte]; exact run
  | empty howed => simp only [eq_false howed, ↓reduceIte]

private theorem arp_of_ite {now : U64} {t s' : Link M A N O N6 R6 D6 Ow OU}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : (if now < t.arp_due then ok (none, t) else Link.request_header mem t) = ok (header, s')) :
    PrepareArp mem now t header s' := by
  by_cases harp : now < t.arp_due
  · simp only [eq_true harp, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .quiet harp
  · simp only [eq_false harp, ↓reduceIte] at h
    exact .request harp h

private theorem ite_of_arp {now : U64} {t s' : Link M A N O N6 R6 D6 Ow OU}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : PrepareArp mem now t header s') :
    (if now < t.arp_due then ok (none, t) else Link.request_header mem t) = ok (header, s') := by
  cases h with
  | quiet harp => simp only [eq_true harp, ↓reduceIte]
  | request harp run => simp only [eq_false harp, ↓reduceIte]; exact run

theorem prepare_to_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (s' : Link M A N O N6 R6 D6 Ow OU)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now = ok (header, s')) :
    PrepareRun mem s now header s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at h
  obtain ⟨s1, hadv, h⟩ := bind_ok_elim h
  obtain ⟨s2, htm, h⟩ := bind_ok_elim h
  obtain ⟨s3, hpr, h⟩ := bind_ok_elim h
  obtain ⟨ready, hready, h⟩ := bind_ok_elim h
  have settle : PrepareSettle mem s now s1 s2 s3 ready :=
    { advance := hadv, timers := timers_of_ite mem htm, prune := prune_of_ite mem hpr, ready := hready }
  by_cases hreq : ready = s3.owed_len
  · simp only [eq_true hreq, ↓reduceIte] at h
    by_cases hdue : s1.now >= s3.due
    · simp only [eq_true hdue, ↓reduceIte] at h
      obtain ⟨len, hlen, h⟩ := bind_ok_elim h
      by_cases hpos : len > 0#usize
      · simp only [eq_true hpos, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .nd settle hreq hdue hlen hpos
      · simp only [eq_false hpos, ↓reduceIte] at h
        obtain ⟨due, hnext, h⟩ := bind_ok_elim h
        exact .due settle hreq hdue hlen hpos hnext (arp_of_ite mem h)
    · simp only [eq_false hdue, ↓reduceIte] at h
      exact .idle settle hreq hdue (arp_of_ite mem h)
  · simp only [eq_false hreq, ↓reduceIte] at h
    obtain ⟨slice, hslice, h⟩ := bind_ok_elim h
    obtain ⟨idx, hidx, h⟩ := bind_ok_elim h
    obtain ⟨o, ho, h⟩ := bind_ok_elim h
    obtain ⟨len, hlen, h⟩ := bind_ok_elim h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .owed settle hreq hslice hidx ho hlen

private theorem prefix_eq {s s1 s2 s3 : Link M A N O N6 R6 D6 Ow OU} {now : U64} {ready : Usize}
    (settle : PrepareSettle mem s now s1 s2 s3 ready) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now =
      (if ready = s3.owed_len then
        if s1.now >= s3.due then do
          let len ← discovery.Link.nd_ready_len mem s3 s1.now
          if len > 0#usize then ok (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), s3)
          else do
            let i ← discovery.Link.next_due mem s3
            if s1.now < s3.arp_due then ok (none, { s3 with due := i })
            else Link.request_header mem { s3 with due := i }
        else
          if s1.now < s3.arp_due then ok (none, s3)
          else Link.request_header mem s3
      else do
        let sl ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s3.owed
        let idx ← ring_at s3.owed_start ready (Slice.len sl)
        let o ← Slice.index_usize sl idx
        let len ← Link.owed_len_of mem o
        ok (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), s3)) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [settle.advance, Std.bind_ok, ite_of_timers mem settle.timers, Std.bind_ok,
    ite_of_prune mem settle.prune, Std.bind_ok, settle.ready, Std.bind_ok]

theorem prepare_of_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (s' : Link M A N O N6 R6 D6 Ow OU) (run : PrepareRun mem s now header s') :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now = ok (header, s') := by
  cases run with
  | owed settle hreq hslice hidx ho hlen =>
    rw [prefix_eq mem settle]
    simp only [eq_false hreq, ↓reduceIte, hslice, hidx, ho, hlen, Std.bind_ok]
  | nd settle hreq hdue hlen hpos =>
    rw [prefix_eq mem settle]
    simp only [eq_true hreq, eq_true hdue, eq_true hpos, ↓reduceIte, hlen, Std.bind_ok]
  | due settle hreq hdue hlen hpos hnext tail =>
    rw [prefix_eq mem settle]
    simp only [eq_true hreq, eq_true hdue, eq_false hpos, ↓reduceIte, hlen, hnext, Std.bind_ok]
    exact ite_of_arp mem tail
  | idle settle hreq hdue tail =>
    rw [prefix_eq mem settle]
    simp only [eq_true hreq, eq_false hdue, ↓reduceIte]
    exact ite_of_arp mem tail

/-- The effect lemma of `Link::prepare`, the only proof that unfolds it. -/
theorem prepare_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now = ok (header, s') ↔
      PrepareRun mem s now header s' :=
  ⟨prepare_to_run mem s now header s', prepare_of_run mem s now header s'⟩

/-- `prepare` reads `now` only through `Link::advance`: two calls whose clock
steps agree are the same call. -/
theorem prepare_advance_congr (s : Link M A N O N6 R6 D6 Ow OU) (now now' : U64)
    (h : Link.advance mem s now' = Link.advance mem s now) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now' =
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [h]

/-! ## Reading a run branch by branch

A proof that follows `prepare` step by step states the prefix as a
`PrepareSettle` and the facts of the branch it is in, and reads the answer
with the lemma of that branch. -/

theorem PrepareTimers.unique {s1 a b : Link M A N O N6 R6 D6 Ow OU}
    (ha : PrepareTimers mem s1 a) (hb : PrepareTimers mem s1 b) : a = b :=
  Result.ok_injective ((ite_of_timers mem ha).symm.trans (ite_of_timers mem hb))

theorem PreparePrune.unique {s2 a b : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (ha : PreparePrune mem s2 now a) (hb : PreparePrune mem s2 now b) : a = b :=
  Result.ok_injective ((ite_of_prune mem ha).symm.trans (ite_of_prune mem hb))

/-- Two settles of the same call agree. -/
structure PrepareSettle.Same (s1 s2 s3 : Link M A N O N6 R6 D6 Ow OU) (ready : Usize)
    (s1' s2' s3' : Link M A N O N6 R6 D6 Ow OU) (ready' : Usize) : Prop where
  clock : s1' = s1
  timers : s2' = s2
  prune : s3' = s3
  ready : ready' = ready

theorem PrepareSettle.unique {s s1 s2 s3 s1' s2' s3' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {ready ready' : Usize}
    (h : PrepareSettle mem s now s1 s2 s3 ready) (h' : PrepareSettle mem s now s1' s2' s3' ready') :
    PrepareSettle.Same s1 s2 s3 ready s1' s2' s3' ready' := by
  have clock : s1' = s1 := Result.ok_injective (h'.advance.symm.trans h.advance)
  subst clock
  have timers : s2' = s2 := h'.timers.unique mem h.timers
  subst timers
  have prune : s3' = s3 := h'.prune.unique mem h.prune
  subst prune
  exact { clock := rfl, timers := rfl, prune := rfl
          ready := Result.ok_injective (h'.ready.symm.trans h.ready) }

variable {mem}

/-- The answer when an owed frame is ready. -/
theorem PrepareRun.owed_of {s s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {ready idx len : Usize}
    {slice : Slice Owed} {o : Owed}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : PrepareRun mem s now header s') (settle : PrepareSettle mem s now s1 s2 s3 ready)
    (hreq : ready ≠ s3.owed_len)
    (hslice : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s3.owed = ok slice)
    (hidx : ring_at s3.owed_start ready (Slice.len slice) = ok idx)
    (ho : Slice.index_usize slice idx = ok o)
    (hlen : Link.owed_len_of mem o = ok len) :
    some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device) = header ∧ s3 = s' := by
  have h := prepare_of_run mem s now header s' run
  rw [prefix_eq mem settle] at h
  simp only [eq_false hreq, ↓reduceIte, hslice, hidx, ho, hlen, Std.bind_ok, ok.injEq,
    Prod.mk.injEq] at h
  exact ⟨h.1, h.2⟩

/-- The answer when the timers are due and ND has a frame. -/
theorem PrepareRun.nd_of {s s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {ready len : Usize}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : PrepareRun mem s now header s') (settle : PrepareSettle mem s now s1 s2 s3 ready)
    (hreq : ready = s3.owed_len) (hdue : s1.now >= s3.due)
    (hlen : discovery.Link.nd_ready_len mem s3 s1.now = ok len) (hpos : len > 0#usize) :
    some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device) = header ∧ s3 = s' := by
  have h := prepare_of_run mem s now header s' run
  rw [prefix_eq mem settle] at h
  simp only [eq_true hreq, eq_true hdue, eq_true hpos, ↓reduceIte, hlen, Std.bind_ok, ok.injEq,
    Prod.mk.injEq] at h
  exact ⟨h.1, h.2⟩

/-- The answer when the timers are due and ND has no frame: the ARP step on the
link with the next deadline stored. -/
theorem PrepareRun.due_of {s s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} {now due : U64}
    {ready len : Usize}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : PrepareRun mem s now header s') (settle : PrepareSettle mem s now s1 s2 s3 ready)
    (hreq : ready = s3.owed_len) (hdue : s1.now >= s3.due)
    (hlen : discovery.Link.nd_ready_len mem s3 s1.now = ok len) (hpos : ¬ (len > 0#usize))
    (hnext : discovery.Link.next_due mem s3 = ok due) :
    PrepareArp mem s1.now { s3 with due := due } header s' := by
  have h := prepare_of_run mem s now header s' run
  rw [prefix_eq mem settle] at h
  simp only [eq_true hreq, eq_true hdue, eq_false hpos, ↓reduceIte, hlen, hnext, Std.bind_ok] at h
  exact arp_of_ite mem h

/-- The answer when the timers are not due: the ARP step. -/
theorem PrepareRun.idle_of {s s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {ready : Usize}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : PrepareRun mem s now header s') (settle : PrepareSettle mem s now s1 s2 s3 ready)
    (hreq : ready = s3.owed_len) (hdue : ¬ (s1.now >= s3.due)) :
    PrepareArp mem s1.now s3 header s' := by
  have h := prepare_of_run mem s now header s' run
  rw [prefix_eq mem settle] at h
  simp only [eq_true hreq, eq_false hdue, ↓reduceIte] at h
  exact arp_of_ite mem h

/-- The ARP step when no request is due answers nothing and keeps the link. -/
theorem PrepareArp.quiet_of {now : U64} {t s' : Link M A N O N6 R6 D6 Ow OU}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (tail : PrepareArp mem now t header s') (harp : now < t.arp_due) :
    none = header ∧ t = s' := by
  cases tail with
  | quiet _ => exact ⟨rfl, rfl⟩
  | request hnot _ => exact absurd harp hnot

/-- The ARP step when a request is due answers `Link::request_header`. -/
theorem PrepareArp.request_of {now : U64} {t s' : Link M A N O N6 R6 D6 Ow OU}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (tail : PrepareArp mem now t header s') (harp : ¬ (now < t.arp_due)) :
    Link.request_header mem t = ok (header, s') := by
  cases tail with
  | quiet hlt => exact absurd hlt harp
  | request _ run => exact run

/-- An answer of no header comes from a branch where no owed frame is ready. -/
theorem PrepareRun.ready_of_none {s s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {ready : Usize}
    (run : PrepareRun mem s now none s') (settle : PrepareSettle mem s now s1 s2 s3 ready) :
    ready = s3.owed_len := by
  cases run with
  | due settle' hreq =>
    have same := settle.unique mem settle'
    rw [← same.ready, ← same.prune]
    exact hreq
  | idle settle' hreq =>
    have same := settle.unique mem settle'
    rw [← same.ready, ← same.prune]
    exact hreq

/-- The timers step when the timers are due. -/
theorem PrepareTimers.run_of {s1 s2 : Link M A N O N6 R6 D6 Ow OU} (h : PrepareTimers mem s1 s2)
    (hdue : s1.now >= s1.due) : discovery.Link.timers mem s1 s1.now = ok s2 := by
  cases h with
  | due _ run => exact run
  | early hnot => exact absurd hdue hnot

/-- The timers step when the timers are not due keeps the link. -/
theorem PrepareTimers.eq_of {s1 s2 : Link M A N O N6 R6 D6 Ow OU} (h : PrepareTimers mem s1 s2)
    (hdue : ¬ (s1.now >= s1.due)) : s1 = s2 := by
  cases h with
  | due hyes _ => exact absurd hyes hdue
  | early _ => rfl

/-- The prune step when frames are owed. -/
theorem PreparePrune.run_of {s2 s3 : Link M A N O N6 R6 D6 Ow OU} {now : U64} (h : PreparePrune mem s2 now s3)
    (howed : s2.owed_len > 0#usize) : discovery.Link.prune_owed mem s2 now = ok s3 := by
  cases h with
  | owed _ run => exact run
  | empty hnot => exact absurd howed hnot

/-- The prune step when no frame is owed keeps the link. -/
theorem PreparePrune.eq_of {s2 s3 : Link M A N O N6 R6 D6 Ow OU} {now : U64} (h : PreparePrune mem s2 now s3)
    (howed : ¬ (s2.owed_len > 0#usize)) : s2 = s3 := by
  cases h with
  | owed hyes _ => exact absurd hyes howed
  | empty _ => rfl

end LinkEffect
