import DhcpEngineServerCommitR
import DhcpEngineServerVendor

/-! # A DHCPACK to a DHCPREQUEST commits the binding

`acknowledge_spec`: `Server::acknowledge` (`engines/dhcp/src/server/acknowledge.rs`)
either changes nothing and answers nothing, or answers with a DHCPACK that
meets `ServerReplyOk` (through `GrantContract`) and commits a binding the
spec's `AckCommits` allows, keeping the invariant. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTableR
  DhcpServerConfigR DhcpServerRequestA DhcpServerRequestB DhcpServerCommitR

namespace DhcpServerAckR

variable {M B O D J : Type} (inst : server.Memory M B O D J)

theorem request_address_spec (r : server.request.Request) (m : Dhcp.Message) {j : List U8} (hr : ReqOf r m j)
    (o : Option U32) (h : server.request.Request.request_address r = ok o) :
    ∀ a, o = some a → m.requestAddr = some (ip a) := by
  intro a ha
  subst ha
  unfold server.request.Request.request_address at h
  unfold Dhcp.Message.requestAddr
  rw [hr.ciaddr]
  by_cases hc : r.header.ciaddr = 0#u32
  · rw [ite_eq_right (by simp [hc])] at h
    have hz : ip r.header.ciaddr = 0 := (ip_eq_zero _).2 hc
    rw [ite_eq_right (by rw [hz]; simp)]
    have hreq := hr.requested
    unfold server.request.Address.valid at h
    cases hq : r.requested with
    | Absent =>
      rw [hq] at h
      simp at h
    | Invalid =>
      rw [hq] at h
      simp at h
    | Valid x =>
      rw [hq] at h hreq
      simp only [ok.injEq, Option.some.injEq] at h
      subst h
      unfold AddrRel at hreq
      exact hreq.2
  · rw [ite_eq_left (by simp [hc])] at h
    simp only [ok.injEq, Option.some.injEq] at h
    subst h
    have hz : ip r.header.ciaddr ≠ 0 := fun h' => hc ((ip_eq_zero _).1 h')
    rw [ite_eq_left hz]

/-- The rows of the table, through the view and the count. -/
theorem rows_get (s : server.Server M B O D J) (i : Nat) :
    (rowsOf inst s)[i]? = if i < s.bindings_len.val then (viewB inst s)[i]? else none := by
  unfold rowsOf
  rw [List.getElem?_take]

/-- What `acknowledge` does. -/
structure AckDone (s : server.Server M B O D J) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (o : server.Outcome) (s' : server.Server M B O D J) (out' : Slice U8) : Prop where
  commit : ∃ slot len dest, o = .Commit slot len dest ∧
    ReplyFacts s.config rx (dbOf inst s) m (.ackRequest m) len dest out' ∧
    Dhcp.AckCommits (specCfg s.config) (dbOf inst s) (dbOf inst s') (nowOf s) rx m
      (msgOf (octs (out'.val.take len.val)))
  inv : Inv inst s.config s'
  now : s'.now_ms = s.now_ms

theorem acknowledge_spec (hg : GrantContract) (laws : Laws inst) (s : server.Server M B O D J)
    (hI : Inv inst s.config s) (r : server.request.Request) (m : Dhcp.Message)
    (rx : Dhcp.IPv4) (pool : Usize) (p : server.config.Pool)
    (hpp : s.config.pools.val[pool.val]? = some p)
    (hnet : poolAt s.config.pools.val (Dhcp.netOf m rx) = some p)
    (key : server.Key) (out : Slice U8) (j : Slice U8)
    (hj : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.arenas.joined = ok j)
    (hRP : ReplyPremises s.config pool key r j m rx out) (htype : m.msgType = some .request)
    (o : Option server.Outcome) (s' : server.Server M B O D J) (out' : Slice U8)
    (h : server.acknowledge.Server.acknowledge inst s r pool key out = ok (o, s', out')) :
    (o = none ∧ s' = s) ∨ ∃ oc, o = some oc ∧ AckDone inst s m rx oc s' out' := by
  have hr := hRP.req
  have hp : pool.val < s.config.pools.val.length := (List.getElem?_eq_some_iff.1 hpp).1
  have hsf := sound_of inst s hI
  have hklen := hRP.keyLen
  have hkey : (specCfg s.config).key m rx = scopedOf s.config.pools.val pool key :=
    key_of_pool s.config pool p hpp m rx hnet key hRP.key
  unfold server.acknowledge.Server.acknowledge at h
  obtain ⟨oa, hoa, h⟩ := bind_eq_ok.1 h
  cases oa with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
  | some a =>
    have hra := request_address_spec r m hr _ hoa a rfl
    simp only at h
    obtain ⟨row, hrow, hfound⟩ := binding_of_spec inst laws s hI pool key hp hklen
    rw [hrow, bind_ok] at h
    have hrowlen : ∀ j, row = some j → j.val < s.bindings_len.val :=
      fun j hj => (hfound.hit j hj).2.1
    have hrowv : ∀ j, row = some j → j.val < (viewB inst s).length :=
      fun j hj => lt_of_lt_of_le (hrowlen j hj) hI.blen
    obtain ⟨g, hgr, h⟩ := bind_eq_ok.1 h
    cases g with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
    | true =>
      obtain ⟨hon, hheld, hgive⟩ := grantable_spec inst laws s hI pool key row a p hpp hklen
        hrowv hgr
      simp only [↓reduceIte] at h
      obtain ⟨al, hal, h⟩ := bind_eq_ok.1 h
      cases al with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at h
        exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
      | some l =>
        obtain ⟨lease, exp⟩ := l
        have hlf := ack_lease_spec inst laws s hI r m hr row hrowlen lease exp hal
        simp only at h
        obtain ⟨so, hso, h⟩ := bind_eq_ok.1 h
        cases so with
        | none =>
          simp only [ok.injEq, Prod.mk.injEq] at h
          exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
        | some sl =>
          have hslot := slot_spec inst laws s hI row sl hso
          simp only at h
          obtain ⟨prm, hprm, hprm0, hprm1⟩ := params_of_spec inst laws s row hrowv
          rw [hprm, bind_ok, hj, bind_ok] at h
          obtain ⟨⟨o3, out1⟩, hacked, h⟩ := bind_eq_ok.1 h
          cases o3 with
          | none =>
            have h' : (ok (none, s, out1) : Result _) = ok (o, s', out') := h
            simp only [ok.injEq, Prod.mk.injEq] at h'
            exact Or.inl ⟨h'.1.symm, h'.2.1.symm⟩
          | some res =>
            obtain ⟨len, dest, recorded⟩ := res
            have h' : (do
                let self1 ← server.acknowledge.Server.commit inst s sl
                  { pool, key, address := a, expires_s := exp, state := server.LeaseState.Live,
                    params := recorded }
                let self2 ← server.acknowledge.Server.forget_offer inst self1 key
                ok (some (server.Outcome.Commit sl len dest), self2, out1)) = ok (o, s', out') := h
            clear h
            obtain ⟨s1, hcommit, h⟩ := bind_eq_ok.1 h'
            obtain ⟨s2, hforget, h⟩ := bind_eq_ok.1 h
            simp only [ok.injEq, Prod.mk.injEq] at h
            obtain ⟨ho, hs2, hout⟩ := h
            subst ho hs2 hout
            right
            refine ⟨_, rfl, ?_⟩
            -- the tables after the commit and the offers let go
            obtain ⟨c1now, c1cfg, c1olen, c1dlen, c1off, c1decl, c1j, c1m, hslv, hview, hlen1⟩ :=
              commit_spec inst laws s sl _ s1 hcommit
            have holen1 : s1.offers_len.val ≤ (viewO inst s1).length := by
              simp only [viewO, c1off, c1olen]
              exact hI.olen
            obtain ⟨f2now, f2cfg, f2blen, f2dlen, f2b, f2decl, f2j, f2m, f2olen, f2off⟩ :=
              forget_offer_spec inst laws s1 holen1 key s2 hforget
            have hle : sl.val ≤ s.bindings_len.val := by
              cases row with
              | some j =>
                rw [hslot.1 j rfl]
                exact le_of_lt (hrowlen j rfl)
              | none =>
                rcases hslot.2 rfl with ⟨he, _⟩ | ⟨hlt, _⟩
                · exact le_of_eq he
                · exact le_of_lt hlt
            have hW1 := commit_written inst s s1 sl _ hslv hview hle hlen1
            have hrows2 : rowsOf inst s2 = rowsOf inst s1 := by
              unfold rowsOf
              rw [f2b, f2blen]
            have hW2 : Written (rowsOf inst s) (rowsOf inst s2) sl.val
                { pool, key, address := a, expires_s := exp, state := server.LeaseState.Live,
                  params := recorded } := by
              rw [hrows2]
              exact hW1
            -- the client's key is on no other row; the row taken is the client's or closed
            have hpw := (pairwise_get _ _).1 hI.keys
            obtain ⟨hfnone, hfsome⟩ := db_binding_found inst s hI _ row hfound
            have hnew : ∀ (i : Nat) y, i ≠ sl.val → (rowsOf inst s)[i]? = some y →
                keyAt s.config.pools.val y ≠ scopedOf s.config.pools.val pool key := by
              intro i y hi hy hyk
              rw [rows_get] at hy
              by_cases hil : i < s.bindings_len.val
              · rw [ite_eq_left hil] at hy
                cases row with
                | none =>
                  obtain ⟨j, hj, _⟩ := hfound.first i y (Nat.zero_le _) hil hy (by simp [hyk])
                  cases hj
                | some j =>
                  obtain ⟨_, hjl, x, hx, hpx⟩ := hfound.hit j rfl
                  have hxk : keyAt s.config.pools.val x = scopedOf s.config.pools.val pool key := by
                    simpa using hpx
                  have hij : i ≠ j.val := by rw [← hslot.1 j rfl]; exact hi
                  have hyr : (rowsOf inst s)[i]? = some y := by rw [rows_get, ite_eq_left hil, hy]
                  have hxr : (rowsOf inst s)[j.val]? = some x := by rw [rows_get, ite_eq_left hjl, hx]
                  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
                  · exact hpw i j.val y x hlt hyr hxr (hyk.trans hxk.symm)
                  · exact hpw j.val i x y hgt hxr hyr (hxk.trans hyk.symm)
              · rw [ite_eq_right hil] at hy
                cases hy
            have hold : ∀ y, (rowsOf inst s)[sl.val]? = some y →
                keyAt s.config.pools.val y = scopedOf s.config.pools.val pool key ∨
                  live y (nowOf s) = false := by
              intro y hy
              rw [rows_get] at hy
              cases row with
              | some j =>
                obtain ⟨_, hjl, x, hx, hpx⟩ := hfound.hit j rfl
                rw [hslot.1 j rfl, ite_eq_left hjl, hx] at hy
                cases hy
                left
                simpa using hpx
              | none =>
                rcases hslot.2 rfl with ⟨he, _⟩ | ⟨hlt, b, hb, hlb⟩
                · rw [ite_eq_right (by omega)] at hy
                  cases hy
                · rw [ite_eq_left hlt, hb] at hy
                  cases hy
                  exact Or.inr hlb
            obtain ⟨hdbk, hdbother⟩ := commit_db inst s s2 hI sl _ _ hW2
              (f2cfg.trans c1cfg) rfl hnew hold
            -- the reply
            have hgrant : server.receive.grant ⟨s.config, pool, key, r, j, prm⟩ .Ack a lease out =
                ok (some (len, dest, recorded), out1) := by
              unfold server.acknowledge.acked at hacked
              exact hacked
            have hrowok : ∀ j, row = some j → ∃ b, (viewB inst s)[j.val]? = some b ∧
                RowOk s.config (nowOf s) b := by
              intro j hj
              obtain ⟨_, hjl, x, hx, _⟩ := hfound.hit j hj
              exact ⟨x, hx, hI.rows x (mem_take_of _ _ _ _ hjl hx)⟩
            have hprmdb : ∀ code, (((dbOf inst s).binding ((specCfg s.config).key m rx)).bind
                fun b => b.params code) = paramsOf prm code := by
              rw [hkey]
              intro code
              cases row with
              | none =>
                rw [hfnone rfl, hprm0 rfl]
                have hE : server.Params.EMPTY.count.val = 0 := by unfold server.Params.EMPTY; rfl
                simp only [Option.bind_none, paramsOf, hE, List.take_zero, List.find?_nil,
                  Option.map_none]
              | some j =>
                obtain ⟨_, b, hb, _, hdb⟩ := hfsome j rfl
                obtain ⟨b', hb', hprmb⟩ := hprm1 j rfl
                rw [hb] at hb'
                cases hb'
                rw [hdb, hprmb]
                rfl
            have hcount : prm.count.val ≤ 154 ∧
                (∀ e ∈ prm.entries.val.take prm.count.val, e.start.val + e.length.val ≤ 308) ∧
                ∀ e ∈ prm.entries.val.take prm.count.val,
                  Dhcp.isConfigParam (oct e.code) = true := by
              cases row with
              | none =>
                rw [hprm0 rfl]
                have hE : server.Params.EMPTY.count.val = 0 := by unfold server.Params.EMPTY; rfl
                refine ⟨by rw [hE]; omega, fun e he => ?_, fun e he => ?_⟩
                · rw [hE, List.take_zero] at he
                  cases he
                · rw [hE, List.take_zero] at he
                  cases he
              | some j =>
                obtain ⟨b, hb, hbok⟩ := hrowok j rfl
                obtain ⟨b', hb', hprmb⟩ := hprm1 j rfl
                rw [hb] at hb'
                cases hb'
                rw [hprmb]
                exact ⟨hbok.count, hbok.entries, hbok.codes⟩
            obtain ⟨hfacts, hy, hdur, hparams, hconv, hrc, hre, hrk⟩ := hg s.config pool key r j prm m rx
              (dbOf inst s) .Ack a lease out len dest recorded out1 hRP hprmdb hcount.1 hcount.2.1
              hcount.2.2 hlf.fine.ne_zero hlf.fine.ne_max (Or.inr ⟨rfl, htype, hra⟩) hgrant
            -- the binding committed
            have hactive : ∀ j b0, row = some j → (viewB inst s)[j.val]? = some b0 →
                live b0 (nowOf s) = true →
                (dbOf inst s).active (nowOf s) (scopedOf s.config.pools.val pool key) =
                  some (bindingOf b0) := by
              intro j b0 hj hb0 hl0
              obtain ⟨_, b, hb, _, hdb⟩ := hfsome j hj
              rw [hb] at hb0
              have hbb := Option.some.inj hb0
              subst hbb
              rw [active_of _ _ b _ hdb, hl0]
              rfl
            refine ⟨⟨sl, len, dest, rfl, hfacts, ?_⟩, ?_, f2now.trans c1now⟩
            · unfold Dhcp.AckCommits
              dsimp only
              rw [hkey, hy]
              refine ⟨on_subnet_of s.config hsf pool p hpp _ hnet a hon, ?_, hgive, ?_, ?_, ?_, ?_⟩
              · rcases hheld with hin | ⟨j, b0, hj, hb0, hl0, ha0⟩
                · left
                  refine ⟨p, List.mem_of_getElem? hpp, ?_, ?_, ?_⟩
                  · simp [specCfg, subnetOf, hnet]
                  · rw [ip_toNat]
                    exact hin.1
                  · rw [ip_toNat]
                    exact hin.2
                · right
                  exact ⟨_, hactive j b0 hj hb0 hl0, by simp [bindingOf, ha0]⟩
              · refine ⟨_, hdbk, rfl, rfl, hlf.unexpired, ⟨_, hdur, hlf.sent⟩,
                  fun c v hc hv => hparams c v hc hv, ?_⟩
                intro hc0 hauth
                rw [hr.ciaddr] at hc0 hauth
                obtain ⟨j, b0, hj, hb0, hl0, ha0, hexp⟩ :=
                  hlf.keep (fun h => hc0 ((ip_eq_zero _).2 h)) hauth
                refine ⟨_, hactive j b0 hj hb0 hl0, ?_, ?_⟩
                · simp [bindingOf, ha0, hr.ciaddr]
                · simp [bindingOf, hexp]
              · simp only [dbOf, f2decl, c1decl, f2dlen, c1dlen]
              · simp only [dbOf, f2decl, c1decl, f2dlen, c1dlen]
              · exact hdbother
            · have hblen2 : s2.bindings_len.val ≤ (viewB inst s2).length := by
                have hv2 : viewB inst s2 = viewB inst s1 := by simp only [viewB, f2b]
                rw [hv2, hview, List.length_set, f2blen, hlen1]
                split
                · rename_i he
                  cases row with
                  | some j =>
                    have := hrowlen j rfl
                    rw [← hslot.1 j rfl] at this
                    omega
                  | none =>
                    rcases hslot.2 rfl with ⟨_, hlt⟩ | ⟨hlt, _⟩
                    · omega
                    · omega
                · exact hI.blen
              have hoffers2 : offersOf inst s2 = (offersOf inst s).filter (keepOffer key) := by
                rw [f2off]
                unfold offersOf
                rw [c1off, c1olen]
              exact commit_inv inst s s2 hI sl _ (keepOffer key) hW2 (f2cfg.trans c1cfg)
                (f2now.trans c1now) (f2decl.trans c1decl) (f2dlen.trans c1dlen) (f2j.trans c1j)
                (f2m.trans c1m) hblen2 f2olen
                hoffers2
                { pool := hp
                  key := hklen
                  count := hrc
                  entries := hre
                  codes := hrk
                  expiry := hlf.fits
                  vendor := fun hsev v hv =>
                    DhcpServerVendor.reply_enc (selfOf s.config) (specCfg s.config) rx
                      (dbOf inst s) m _ hfacts.2.2
                      (DhcpServerVendor.cfg_enc s.config hRP.sound hsev)
                      (DhcpServerVendor.db_enc inst s.config s hI hsev) v
                      (hconv 43 v (by decide) hv) } hnew

end DhcpServerAckR
