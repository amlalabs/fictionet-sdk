import Engine

/-! # Reading a delivery where it lies

`read_with` gives an application the oldest delivery of a binding in its
queue slot (`Queue::front_mut`), charges it back to the row's counts, and
drops it there (`Queue::discard`), so it is never moved out.
`read_with_refines` is `read_refines` for it: for every closure that
returns `g d` on a delivery `d`, the engine answers `g` of the delivery the
spec's `userOutput` gives, and is left in the state the spec is left in.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpReadWith

variable {P B R F : Type} {N M : Usize}

/-- `front_mut` on an empty queue gives nothing and puts the queue back as
it was. -/
theorem front_mut_empty {T : Type} {L : Usize} (q : fictionet_core.queue.Queue T L)
    (h : QueueProofs.Holds q []) :
    fictionet_core.queue.Queue.front_mut q = ok (none, fun _ => q) := by
  have hz : q.len = 0#usize := by
    have := h.1
    apply UScalar.eq_of_val_eq
    simpa using this
  unfold fictionet_core.queue.Queue.front_mut
  simp [hz]

/-- `read_with` on row `i`, holding endpoint `k`: as `take_refines`, with
the closure's answer on the delivery in place of the delivery. -/
theorem take_with_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8))
    (fInst : core.ops.function.FnOnce F (Delivery B) R)
    (f : F) (g : Delivery B → R) (hf : ∀ d, fInst.call_once f d = ok (g d))
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a) (i : Usize) (k : Binding)
    (v : Counts) (hi : i.val < s.bindings.table.rows.val.length)
    (hrow : s.bindings.table.rows.val[i.val] = some (k, v)) :
    ∃ (od : Option (Delivery B)) (s' : Udp P B N M), (do
        let (q, index_mut_back) ← Array.index_mut_usize s.inboxes i
        let (o1, front_mut_back) ← fictionet_core.queue.Queue.front_mut q
        match o1 with
        | none =>
          let q1 := front_mut_back none
          let a := index_mut_back q1
          ok (none, { s with inboxes := a })
        | some delivery =>
          let charge1 ← charge delivery
          let value ← fInst.call_once f delivery
          let q1 := front_mut_back o1
          let a := index_mut_back q1
          let self1 ← Udp.refund ipI asRef { s with inboxes := a } i charge1
          let (q2, index_mut_back1) ← Array.index_mut_usize self1.inboxes i
          let q3 ← fictionet_core.queue.Queue.discard q2
          let a1 := index_mut_back1 q3
          ok (some value, { self1 with inboxes := a1 })) = ok (od.map g, s') ∧
      od.map (delivery bytes) = (UdpSpec.userOutput a (binding k)).1 ∧
      Rel bytes s' (UdpSpec.userOutput a (binding k)).2 ∧ s'.ip = s.ip := by
  have hii : i.val < s.inboxes.val.length := by rw [inboxes_length]; exact hi
  have hrowok := h.row i.val hi
  rw [hrow] at hrowok
  obtain ⟨⟨sel, ibk⟩, hacc, hsel, hibk⟩ :=
    TableProofs.ok_of_spec (Array.index_mut_usize_spec s.inboxes i hii)
  subst hsel
  subst hibk
  obtain ⟨gback, hget, hgb⟩ := EndpointsProofs.get_mut_spec s.bindings i
  have hval : (s.bindings.table.rows.val[i.val]?).bind TableProofs.valueOf = some v := by
    rw [List.getElem?_eq_getElem hi, hrow]; rfl
  rw [hval] at hget
  have hgetv : Endpoints.get s.bindings i = ok (some v) := by
    rw [EndpointsProofs.get_spec, List.getElem?_eq_getElem hi, hrow]; rfl
  obtain ⟨xs, hq, hm, huv, hrp, hd⟩ := hrowok
  have hkb : binding k ∈ a.bound := (h.bound.1 k).mp ⟨i.val, hi, by rw [hrow]; rfl⟩
  have hsame : s.bindings.table.rows.val = s.bindings.table.rows.val.set i.val (some (k, v)) := by
    rw [← hrow]; exact (List.set_getElem_self hi).symm
  cases xs with
  | nil =>
    have he : a.inbox (binding k) = [] := by rw [← hm]; rfl
    rw [hacc, bind_ok]
    simp only [uncurry_apply_pair, front_mut_empty _ hq, bind_ok]
    refine ⟨none, { s with inboxes := s.inboxes.set i s.inboxes.val[i.val] }, rfl,
      by simp [UdpSpec.userOutput, he], ?_, rfl⟩
    simp only [UdpSpec.userOutput, he]
    have := h.set_row bytes i hi k v hrow [] v s.inboxes.val[i.val] s.bindings hsame
      ⟨[], hq, by simp [setInbox], by rw [huv, used_eq, used_eq]; simp [setInbox, he],
        by rw [hrp, reports_eq, reports_eq]; simp [setInbox, he], by simp⟩
      (by rw [used_eq]; simp [setInbox]) (by rw [reports_eq]; simp [setInbox]) s.full
      (by rw [h.full, fullCount_setInbox_same a _ _ h.nodup hkb
            (by rw [reports_eq, reports_eq]; simp [setInbox, he])])
    rw [← he, setInbox_self] at this
    exact this
  | cons d rest =>
    have he : a.inbox (binding k) = delivery bytes d :: rest.map (delivery bytes) := by
      rw [← hm]; rfl
    have hdd := hd d (List.mem_cons_self ..)
    obtain ⟨fb, hfm, hfb⟩ := QueueProofs.front_mut_spec _ (d :: rest) hq
    have hq1 := hfb d rest d rfl
    obtain ⟨⟨sel2, ibk2⟩, hacc2, hsel2, hibk2⟩ :=
      TableProofs.ok_of_spec (Array.index_mut_usize_spec (s.inboxes.set i (fb (some d))) i
        (by simpa using hii))
    have hsel2' : sel2 = fb (some d) := by
      rw [hsel2]; simp [Std.Array.set_val_eq]
    subst hsel2'
    subst hibk2
    obtain ⟨q3, hdis, hq3⟩ := QueueProofs.discard_spec _ (d :: rest) hq1
    have hss : (s.inboxes.set i (fb (some d))).set i q3 = s.inboxes.set i q3 := by
      apply Std.Array.ext
      simp [Std.Array.set_val_eq]
    have husum : v.used.val = specCost (delivery bytes d) +
        ((rest.map (delivery bytes)).map specCost).sum := by
      rw [huv, used_eq, he]; simp
    have hrsum : v.reports.val = specCount (delivery bytes d) +
        ((rest.map (delivery bytes)).map specCount).sum := by
      rw [hrp, reports_eq, he]; simp
    have hused' : UdpSpec.used (setInbox a (binding k) (rest.map (delivery bytes))) (binding k)
        = ((rest.map (delivery bytes)).map specCost).sum := by
      rw [used_eq]; simp [setInbox]
    have hreports' :
        UdpSpec.reports (setInbox a (binding k) (rest.map (delivery bytes))) (binding k)
          = ((rest.map (delivery bytes)).map specCount).sum := by
      rw [reports_eq]; simp [setInbox]
    have hrwk := h.reportsWithin _ hkb
    have finish : ∀ (v' : Counts) (f : Usize),
        v'.used.val = v.used.val - specCost (delivery bytes d) →
        v'.reports.val = v.reports.val - specCount (delivery bytes d) →
        f.val = fullCount (setInbox a (binding k) (rest.map (delivery bytes))) →
        Rel bytes { s with bindings := gback (some v'), inboxes := s.inboxes.set i q3, full := f }
          (UdpSpec.userOutput a (binding k)).2 := by
      intro v' f huv' hrp' hf'
      simp only [UdpSpec.userOutput, he]
      exact h.set_row bytes i hi k v hrow _ v' q3 (gback (some v'))
        (by rw [hgb, modify_put _ _ hi k v v' hrow])
        ⟨rest, hq3, by simp [setInbox], by rw [hused', huv']; omega,
          by rw [hreports', hrp']; omega,
          fun x hx => hd x (List.mem_cons_of_mem _ hx)⟩
        (by rw [hused']; have := h.within _ hkb
            rw [used_eq, he, List.map_cons, List.sum_cons] at this; omega)
        (by rw [hreports']; have := h.reportsWithin _ hkb
            rw [reports_eq, he, List.map_cons, List.sum_cons] at this; omega)
        f hf'
    have hout : (some d).map (delivery bytes) = (UdpSpec.userOutput a (binding k)).1 := by
      simp [UdpSpec.userOutput, he]
    rw [hacc, bind_ok]
    simp only [uncurry_apply_pair, hfm, bind_ok]
    cases d with
    | Datagram rr =>
      obtain ⟨h1, h2, h3⟩ := hdd
      have hc : specCost (delivery bytes (.Datagram rr)) = rr.data.«end».val :=
        cost_delivery bytes (.Datagram rr) ⟨h1, h2, h3⟩
      obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.sub_spec (x := rr.data.«end»)
        (y := rr.data.start) (by omega))
      obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (Usize.add_spec (x := x)
        (y := fictionet_proto_udp.udp.HEADER_LEN) (by
          clear * - hxv h1 h2
          rw [header_len_val]; scalar_tac))
      have hyv' : y.val = rr.data.«end».val := by rw [hyv, hxv.1, header_len_val]; omega
      obtain ⟨u, hu, huv'⟩ := Library.ok_of_spec (Usize.sub_spec (x := v.used) (y := y)
        (by rw [hyv', husum, hc]; omega))
      refine ⟨some (.Datagram rr), _, ?_, hout,
        finish { v with used := u } s.full (by rw [huv'.1, hyv', hc])
          (by simp [delivery, specCount])
          (by rw [h.full, fullCount_setInbox_same a _ _ h.nodup hkb
                (by rw [hreports', ← hrp, hrsum]; simp [delivery, specCount])]), rfl⟩
      simp [hx, hy, hf, hget, hu, hacc2, hdis, hss, charge, Udp.refund]
    | IcmpError ee =>
      have hc : specCount (delivery bytes (.IcmpError ee)) = 1 := rfl
      obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.sub_spec (x := v.reports)
        (y := 1#usize) (by simp; rw [hrsum, hc]; omega))
      have hcount := fullCount_report_read a (binding k) (rest.map (delivery bytes)) h.nodup hkb
        hrwk (by rw [hreports', ← hrp, hrsum, hc]; omega)
      have hwas := full_decide v.reports s.config.report_capacity _ _ hrp h.reportCapacity.symm hrwk
      by_cases hwf : v.reports = s.config.report_capacity
      · have hfa : isFull a (binding k) = true := by
          rw [isFull, ← hwas]; simp [hwf]
        rw [hfa] at hcount
        simp at hcount
        obtain ⟨fm, hfm', hfmv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s.full)
          (y := 1#usize) (by simp; rw [h.full]; omega))
        have hr' : s.config.report_capacity - 1#usize = ok r := hwf ▸ hr
        refine ⟨some (.IcmpError ee), _, ?_, hout,
          finish { v with reports := r } fm (by simp [delivery, specCost])
            (by rw [hrv.1, hc]; simp)
            (by rw [hfmv.1, h.full]; simp; omega), rfl⟩
        simp [hf, hget, hr', hgetv, hwf, hfm', hacc2, hdis, hss, charge, Udp.refund,
          Udp.report_read, Udp.row_full]
      · have hfa : isFull a (binding k) = false := by
          rw [isFull, ← hwas]; simp [hwf]
        rw [hfa] at hcount
        simp at hcount
        refine ⟨some (.IcmpError ee), _, ?_, hout,
          finish { v with reports := r } s.full (by simp [delivery, specCost])
            (by rw [hrv.1, hc]; simp)
            (by rw [h.full]; omega), rfl⟩
        simp [hf, hget, hr, hgetv, hwf, hacc2, hdis, hss, charge, Udp.refund,
          Udp.report_read, Udp.row_full]

/-- `drainUser` through `read_with`, for every state, endpoint and closure
that returns `g d` on each delivery `d`: the engine answers `g` of the
oldest unread delivery of that endpoint, the one the spec's `userOutput`
gives, and is left as the spec is left. -/
theorem read_with_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (fInst : core.ops.function.FnOnce F (Delivery B) R)
    (f : F) (g : Delivery B → R) (hf : ∀ d, fInst.call_once f d = ok (g d))
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a) (b : Binding) :
    ∃ (od : Option (Delivery B)) (s' : Udp P B N M), Udp.read_with ipI asRef fInst s b f = ok (od.map g, s') ∧
      od.map (delivery bytes) = (UdpSpec.userOutput a (binding b)).1 ∧
      Rel bytes s' (UdpSpec.userOutput a (binding b)).2 ∧ s'.ip = s.ip := by
  obtain ⟨r, hr, hs, hn⟩ := find_exact s.bindings.table b
  unfold Udp.read_with Endpoints.find
  simp only [hr, bind_ok]
  cases r with
  | none =>
    have hnb : binding b ∉ a.bound := by
      intro hm
      obtain ⟨i, hi, hk⟩ := (h.bound.1 b).mpr hm
      exact hn rfl i hi hk
    have he := h.unbound _ hnb
    refine ⟨none, s, rfl, by simp [UdpSpec.userOutput, he], ?_, rfl⟩
    simp only [UdpSpec.userOutput, he]
    exact h
  | some i =>
    obtain ⟨hi, hk⟩ := hs i rfl
    cases hrow : s.bindings.table.rows.val[i.val] with
    | none => rw [hrow] at hk; cases hk
    | some e =>
      rcases e with ⟨k, v⟩
      rw [hrow] at hk
      simp only [TableProofs.keyOf, Option.some.injEq] at hk
      subst hk
      exact take_with_refines bytes ipI asRef fInst f g hf s a h i k v hi hrow

#print axioms read_with_refines

end UdpReadWith
