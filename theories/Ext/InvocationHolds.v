(** Physical pin conservation for the restricted invocation profile. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From Cordis Require Import Service Calculus Preservation Ordering Termination Runtime Dynamic.
From Cordis Require Import Ext.Intersect Ext.IntersectLive Ext.InvocationIntersect.
Import ListNotations.

Section Holds.
  Context {K : Type} (keq : forall a b : K, {a = b} + {a <> b}).
  Context (S : Service) {C Payload : Type} (program : C -> @IComponent K S C Payload).

  Local Notation State := (@State K S C).
  Local Notation Inv := (@InvocationState K S C).
  Local Notation Table := (progE S program None).
  Local Notation IStep := (istep keq S program).
  Local Notation Step := (invocation_step keq S program).
  Local Notation run := (invocation_run keq S program).

  Definition pinned (γ : State) owner child (view : @View K) :=
    exists f, fibers S γ child = Some f /\ parent S f = Some owner /\
      disposed S f = false /\ is_installed S (life S f) = true /\
      view_of S (life S f) = view.

  Lemma marked_live (s : Inv) owner child f :
    In (owner, child) (admitted S s) -> fibers S (underlying S s) child = Some f ->
    live_scope S s owner = true.
  Proof.
    intros Hin Hf. unfold live_scope. apply existsb_exists.
    exists (owner, child). split; [exact Hin|].
    cbn. now rewrite Nat.eqb_refl, Hf.
  Qed.

  Lemma marked_pending (s : Inv) owner child f :
    In (owner, child) (admitted S s) -> fibers S (underlying S s) child = Some f ->
    disposed S f = false -> pending_scope S s child = true.
  Proof.
    intros Hin Hf Hdis. unfold pending_scope. rewrite Hf, Hdis. cbn.
    apply existsb_exists. exists (owner, child). split; [exact Hin|].
    apply Nat.eqb_refl.
  Qed.

  Lemma allowed_avoids_scope (s : Inv) child l :
    pending_scope S s child = true -> core_allowed S s l = true ->
    may_revoke_view l <> Some child.
  Proof.
    intros P G Hr. unfold core_allowed in G. now rewrite Hr, P in G.
  Qed.

  Lemma allowed_avoids_owner (s : Inv) owner l :
    live_scope S s owner = true -> core_allowed S s l = true ->
    retiring_actor l <> Some owner.
  Proof.
    intros P G Hr. unfold core_allowed in G.
    apply andb_true_iff in G as [_ G]. now rewrite Hr, P in G.
  Qed.

  Lemma pinned_at_set_life γ owner child view actor f l :
    pinned γ owner child view -> child <> actor ->
    pinned (set_life S γ actor f l) owner child view.
  Proof.
    intros (g & Hg & Hp & Hd & Hi & Hv) Hne.
    exists g. rewrite fibers_set_life, (proj2 (Nat.eqb_neq _ _) Hne).
    now repeat split.
  Qed.

  Lemma pinned_at_set_fiber γ owner child view actor f :
    pinned γ owner child view -> child <> actor ->
    pinned (set_fiber S γ actor f) owner child view.
  Proof.
    intros (g & Hg & Hp & Hd & Hi & Hv) Hne.
    exists g. unfold set_fiber, with_fibers, fupd.
    cbn [fibers]. rewrite (proj2 (Nat.eqb_neq _ _) Hne).
    now repeat split.
  Qed.

  Lemma pinned_frame γ γ' owner child view :
    fibers S γ' child = fibers S γ child ->
    pinned γ owner child view -> pinned γ' owner child view.
  Proof. intros E (f & Hf & Hp & Hd & Hi & Hv). exists f. now rewrite E. Qed.

  Lemma load_step_preserves_pin γ owner child view n f P acc w :
    WF keq S Table γ -> fibers S γ n = Some f -> life S f = Loading S P acc w ->
    pinned γ owner child view ->
    pinned (load_step keq S Table γ n f P acc w) owner child view.
  Proof.
    intros W Hn Hl Hpin.
    destruct (load_step_shape keq S Table γ n f P acc w W Hn Hl)
      as (middle & new_life & -> & [Keeps _] & Hview & Htag).
    destruct (Nat.eq_dec child n) as [->|Hne].
    - destruct Hpin as (g & Hg & Hp & Hd & Hi & Hv).
      rewrite Hn in Hg. injection Hg as <-.
      exists (mkFiber S (Calculus.comp S f) (parent S f) (disposed S f) new_life).
      rewrite fibers_set_life, Nat.eqb_refl. cbn [parent disposed life].
      repeat split; try assumption.
      + destruct new_life; cbn [tag is_installed] in *; intuition discriminate.
      + rewrite Hview. now rewrite Hl in Hv.
    - apply pinned_at_set_life; [|exact Hne].
      destruct Hpin as (g & Hg & Hp & Hd & Hi & Hv).
      exists g. now repeat split; try apply Keeps.
  Qed.

  Theorem ordinary_step_preserves_pin s after owner child view l :
    WF keq S Table (underlying S s) -> SpawnOwn S (underlying S s) ->
    In (owner, child) (admitted S s) -> pinned (underlying S s) owner child view ->
    Step s (Core l) = Some after -> pinned (underlying S after) owner child view.
  Proof.
    intros W Own Hin P H.
    pose proof P as P0. destruct P0 as (g & Hg & Hp & Hd & Hi & _).
    pose proof (marked_live s owner child g Hin Hg) as Hlive.
    pose proof (marked_pending s owner child g Hin Hg Hd) as Hpending.
    pose proof (core_projects keq S program s l after H) as Hstep.
    cbn [invocation_step] in H.
    destruct (core_allowed S s l) eqn:Hallowed; [|discriminate].
    pose proof (allowed_avoids_scope s child l Hpending Hallowed) as Hno_scope.
    pose proof (allowed_avoids_owner s owner l Hlive Hallowed) as Hno_owner.
    cbn [istep] in Hstep.
    remember (underlying S s) as γ eqn:Hs.
    remember (underlying S after) as γ' eqn:Hafter.
    assert (Hold : forall n, child <> n -> forall f,
      pinned (set_fiber S γ n f) owner child view)
      by (intros; now apply pinned_at_set_fiber).
    destruct l as [c|n|n|n|n|n|n|n|n|n|n|n i|n]; cbn [Calculus.step] in Hstep.
    - destruct (conflict keq S Table γ c); [discriminate|].
      injection Hstep as <-.
      eapply pinned_frame; [|exact P]. cbn. unfold fupd.
      destruct (Nat.eqb_spec child (next S γ)); [|reflexivity].
      exfalso. pose proof (wf_names keq S Table γ W child g Hg). lia.
    - destruct (fibers S γ n) as [f|]; [|discriminate]. injection Hstep as <-.
      apply Hold. cbn in Hno_scope. congruence.
    - destruct (fibers S γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life S f) as [[z|]| | |] eqn:Hl; try discriminate.
      injection Hstep as <-. apply pinned_at_set_life; [exact P|].
      intro E. subst n. rewrite Hg in Hn. injection Hn as <-.
      now rewrite Hl in Hi.
    - destruct (fibers S γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life S f) as [[z|]| | |] eqn:Hl; try discriminate.
      destruct (target S Table γ n); [|discriminate]. injection Hstep as <-.
      apply pinned_at_set_life; [exact P|].
      intro E. subst n. rewrite Hg in Hn. injection Hn as <-.
      now rewrite Hl in Hi.
    - destruct (fibers S γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life S f) as [|pf acc w| |] eqn:Hl; try discriminate.
      destruct (may_step keq S Table γ n pf w); [|discriminate].
      injection Hstep as <-. exact (load_step_preserves_pin γ owner child view n f pf acc w W Hn Hl P).
    - destruct (fibers S γ n) as [f|]; [|discriminate].
      destruct (life S f) as [|pf acc w| |]; try discriminate.
      destruct (target_is keq S Table γ n w); [discriminate|]. injection Hstep as <-.
      apply pinned_at_set_life; [exact P|]. cbn in Hno_scope. congruence.
    - destruct (fibers S γ n) as [f|]; [|discriminate].
      destruct (life S f) as [| |acc w|]; try discriminate.
      destruct (target_is keq S Table γ n w); [discriminate|]. injection Hstep as <-.
      apply pinned_at_set_life; [exact P|]. cbn in Hno_scope. congruence.
    - destruct (fibers S γ n) as [f|]; [|discriminate].
      destruct (life S f) as [| | |[|u acc] w z]; try discriminate.
      destruct (held S γ n (u :: acc)); [discriminate|].
      destruct (undo_step_shape keq S γ γ' n f u acc w z Hstep) as (middle & -> & Ef).
      apply pinned_at_set_life; [|cbn in Hno_scope; congruence].
      eapply pinned_frame; [rewrite Ef; reflexivity|exact P].
    - destruct (fibers S γ n) as [f|] eqn:Hn; [|discriminate].
      destruct (life S f) as [| | |[|[k p tok undo|k p|m] acc] w z] eqn:Hl;
        try discriminate.
      destruct (fibers S γ m) as [retired|] eqn:Hm; [|discriminate].
      destruct (held S γ n (USpawn S m :: acc) || disposed S retired);
        [discriminate|]. injection Hstep as <-.
      apply Hold. intro E. subst m. rewrite Hg in Hm. injection Hm as <-.
      assert (Hlink : parent S g = Some n).
      { eapply Own; [exact Hn|rewrite Hl; now left|exact Hg]. }
      cbn in Hno_owner. congruence.
    - destruct (fibers S γ n) as [f|]; [|discriminate].
      destruct (life S f) as [| | |[|u acc] w z]; try discriminate.
      injection Hstep as <-.
      apply pinned_at_set_life; [exact P|]. cbn in Hno_scope. congruence.
    - destruct (fibers S γ n) as [f|]; [|discriminate].
      destruct (life S f); try discriminate.
      destruct (disposed S f && negb (has_child S γ n)); [|discriminate]. injection Hstep as <-.
      eapply pinned_frame; [|exact P]. cbn. unfold fupd.
      destruct (Nat.eqb_spec child n); [|reflexivity].
      subst n. exfalso. apply Hno_scope. reflexivity.
    - destruct (fibers S γ n) as [f|]; [|discriminate].
      destruct (life S f); try discriminate.
      destruct i; discriminate.
    - destruct (fibers S γ n) as [f|]; [|discriminate].
      destruct (disposed S f); [discriminate|].
      destruct (life S f); try discriminate; injection Hstep as <-.
      all: apply pinned_at_set_life; [exact P|cbn in Hno_scope; congruence].
  Qed.
  Lemma reaction_preserves_pin before after actor slot event owner child view :
    WF keq S Table before -> pinned before owner child view ->
    IStep before (IReact actor slot event) = Some after ->
    pinned after owner child view.
  Proof.
    intros W (g & Hg & Hp & Hd & Hi & Hv) Hstep.
    cbn [istep] in Hstep.
    pose proof (Runtime.react_shape keq S (progE S program (Some event))
                  before after actor slot Hstep)
      as (f & acc & w & selected & Hf & Hl & _ & _ & ->).
    assert (Hfresh : Nat.eqb child (next S before) = false).
    { apply Nat.eqb_neq. pose proof (wf_names keq S Table before W _ _ Hg). lia. }
    destruct (Nat.eqb_spec child actor) as [->|Hother].
    - rewrite Hg in Hf. injection Hf as <-.
      exists (mkFiber S (Calculus.comp S g) (parent S g) (disposed S g)
                (Active S (USpawn S (next S before) :: acc) w)).
      rewrite fibers_set_life, Nat.eqb_refl. cbn [parent disposed life is_installed view_of].
      repeat split; try assumption. now rewrite Hl in Hv.
    - apply pinned_at_set_life; [|exact Hother].
      exists g. cbn [fibers bump with_fibers]. unfold fupd. rewrite Hfresh.
      now repeat split.
  Qed.

  Lemma begin_preserves_other_pin before after scope owner child view :
    child <> scope -> pinned before owner child view ->
    IStep before (ICore (LBegin scope)) = Some after ->
    pinned after owner child view.
  Proof.
    intros Hne P H. cbn [istep Calculus.step] in H.
    destruct (fibers S before scope) as [f|]; [|discriminate].
    destruct (life S f) as [[z|]| | |]; try discriminate.
    destruct (target S Table before scope); [|discriminate].
    injection H as <-. now apply pinned_at_set_life.
  Qed.

  Lemma dispose_preserves_other_pin before after scope owner child view :
    child <> scope -> pinned before owner child view ->
    IStep before (ICore (ODispose scope)) = Some after ->
    pinned after owner child view.
  Proof.
    intros Hne P H. cbn [istep Calculus.step] in H.
    destruct (fibers S before scope) as [f|]; [|discriminate].
    injection H as <-. now apply pinned_at_set_fiber.
  Qed.

  Theorem unsettled_step_preserves_pin s after owner child view l :
    WF keq S Table (underlying S s) -> SpawnOwn S (underlying S s) ->
    In (owner, child) (admitted S s) -> pinned (underlying S s) owner child view ->
    l <> Confirm child -> l <> Expire child -> Step s l = Some after ->
    pinned (underlying S after) owner child view.
  Proof.
    intros W Own Hin P Hconfirm Hexpire H.
    destruct l as [l|actor slot event|scope|scope].
    - exact (ordinary_step_preserves_pin s after owner child view l W Own Hin P H).
    - cbn [invocation_step] in H.
      destruct (admit_scope_checks_open_endpoints keq S program _ _ _ _ _ H)
        as (begun & Hatomic & _ & ->).
      cbn [underlying].
      destruct (atomic_admission_projects_and_inherits keq S program
                  (underlying S s) actor slot event begun Hatomic) as [Hword _].
      cbn [irun] in Hword.
      destruct (IStep (underlying S s) (IReact actor slot event)) as [staged|] eqn:Hreact;
        [|discriminate].
      destruct (IStep staged (ICore (LBegin (next S (underlying S s))))) as [after|] eqn:Hbegin;
        [|discriminate].
      injection Hword as <-.
      eapply begin_preserves_other_pin; [| eapply reaction_preserves_pin; eauto |exact Hbegin].
      destruct P as (f & Hf & _).
      pose proof (wf_names keq S Table (underlying S s) W _ _ Hf). lia.
    - eapply (dispose_preserves_other_pin (underlying S s) (underlying S after) scope owner child view);
        [congruence|exact P|].
      exact (settle_scope_projects keq S program s scope HostConfirmed after H).
    - cbn [invocation_step] in H.
      destruct (blocks_retirement S s scope); [|discriminate].
      eapply (dispose_preserves_other_pin (underlying S s) (underlying S after) scope owner child view);
        [congruence|exact P|].
      exact (settle_scope_projects keq S program s scope ForcedExpired after H).
  Qed.

  (** A recorded child is checked against its actual fiber, even after the
      host's confirmation. Confirmation alone cannot release the owner. *)
  Theorem owner_cleanup_requires_physical_absence s after owner child l :
    In (owner, child) (admitted S s) ->
    retiring_actor l = Some owner -> Step s (Core l) = Some after ->
    fibers S (underlying S s) child = None.
  Proof.
    intros Hin Hr H. cbn [invocation_step] in H.
    destruct (core_allowed S s l) eqn:G; [|discriminate].
    destruct (fibers S (underlying S s) child) as [f|] eqn:Hf; [|reflexivity].
    pose proof (marked_live s owner child f Hin Hf) as Live.
    exfalso. exact (allowed_avoids_owner s owner l Live G Hr).
  Qed.

  Lemma core_transition_keeps_ledger s after l :
    core_transition keq S program s l = Some after -> admitted S after = admitted S s.
  Proof.
    unfold core_transition. destruct (IStep (underlying S s) (ICore l)); cbn;
      [intros [= <-]; reflexivity|discriminate].
  Qed.

  Lemma settle_scope_keeps_ledger s after child outcome :
    settle_scope keq S program s child outcome = Some after ->
    admitted S after = admitted S s.
  Proof.
    unfold settle_scope. destruct (pending_scope S s child && negb (logged S s child)); [|discriminate].
    destruct (core_transition keq S program s (ODispose child)) as [mid|] eqn:Hcore; cbn;
      [intros [= <-]|discriminate].
    destruct outcome; now apply core_transition_keeps_ledger in Hcore.
  Qed.

  Lemma step_keeps_admission s after l owner child :
    Step s l = Some after -> In (owner, child) (admitted S s) ->
    In (owner, child) (admitted S after).
  Proof.
    destruct l as [l|actor slot event|scope|scope]; cbn [invocation_step]; intro H.
    - destruct (core_allowed S s l); [|discriminate].
      now rewrite (core_transition_keeps_ledger s after l H).
    - destruct (admit_scope_checks_open_endpoints keq S program _ _ _ _ _ H)
        as (? & _ & _ & ->). cbn. now right.
    - now rewrite (settle_scope_keeps_ledger s after scope HostConfirmed H).
    - destruct (blocks_retirement S s scope); [|discriminate].
      now rewrite (settle_scope_keeps_ledger s after scope ForcedExpired H).
  Qed.

  Lemma step_preserves_underlying_reachability s after l :
    IReachable keq S program (underlying S s) ->
    Step s l = Some after -> IReachable keq S program (underlying S after).
  Proof.
    intros [prefix Start] H.
    destruct (step_projects keq S program s l after H) as [suffix Hsuffix].
    exists (prefix ++ suffix). now rewrite (irun_cat keq S program), Start.
  Qed.

  Theorem recorded_admission_opens_physical_pin s after owner slot event :
    WF keq S Table (underlying S s) ->
    Step s (Admit owner slot event) = Some after ->
    let child := next S (underlying S s) in
    In (owner, child) (admitted S after) /\
    exists captured, pinned (underlying S after) owner child captured.
  Proof.
    intros W H. cbn [invocation_step] in H.
    destruct (admit_scope_checks_open_endpoints keq S program _ _ _ _ _ H)
      as (begun & Ha & _ & ->).
    cbn [admitted underlying]. split; [now left|].
    destruct (atomic_admission_starts_fresh_child keq S program
                (underlying S s) owner slot event begun W Ha)
      as (_ & selected & captured & Hf).
    exists captured, (mkFiber S selected (Some owner) false
                  (Loading S (body S (Table selected)) [] captured)).
    now repeat split.
  Qed.

  Section Prefixes.
    Context (ceq : forall a b : C, {a = b} + {a <> b}) (budget : nat).
    Hypothesis bounded : forall c, Bounded S budget (ibody S (program c)).

    Theorem unsettled_prefix_preserves_pin s ls after owner child view :
      IReachable keq S program (underlying S s) ->
      In (owner, child) (admitted S s) -> pinned (underlying S s) owner child view ->
      ~ In (Confirm child) ls -> ~ In (Expire child) ls -> run s ls = Some after ->
      In (owner, child) (admitted S after) /\ pinned (underlying S after) owner child view.
    Proof.
      revert s. induction ls as [|l rest IH]; intros s Reach Hin P Hconfirm Hexpire Hrun.
      - cbn in Hrun. injection Hrun as <-. auto.
      - cbn [invocation_run] in Hrun.
        destruct (Step s l) as [mid|] eqn:Hstep; [|discriminate].
        pose proof (iinv_reachable keq S ceq program budget bounded (underlying S s) Reach) as I.
        apply (IH mid).
        + exact (step_preserves_underlying_reachability s mid l Reach Hstep).
        + exact (step_keeps_admission s mid l owner child Hstep Hin).
        + eapply unsettled_step_preserves_pin; try eassumption.
          * exact (ii_wf keq S program budget (underlying S s) I).
          * exact (ii_so keq S program budget (underlying S s) I).
          * intro E. apply Hconfirm. now left.
          * intro E. apply Hexpire. now left.
        + intro Contains. apply Hconfirm. now right.
        + intro Contains. apply Hexpire. now right.
        + exact Hrun.
    Qed.

    (** Reuse the Core provision/owner lifetime theorem on the exact
        retained view in the reached Intersect state. *)
    Corollary unsettled_prefix_keeps_exact_provider s ls after owner child view k p :
      IReachable keq S program (underlying S s) ->
      In (owner, child) (admitted S s) -> pinned (underlying S s) owner child view ->
      In (k, p) view -> ~ In (Confirm child) ls -> ~ In (Expire child) ls -> run s ls = Some after ->
      exists binding provider,
        binds S (underlying S after) k = Some binding /\ pid S binding = p /\
        fibers S (underlying S after) (Calculus.owner S binding) = Some provider /\
        is_installed S (life S provider) = true.
    Proof.
      intros [prefix Start] Hin P Hv Hconfirm Hexpire Hrun.
      destruct (unsettled_prefix_preserves_pin s ls after owner child view
                  (ex_intro _ prefix Start) Hin P Hconfirm Hexpire Hrun)
        as (_ & f & Hf & _ & _ & _ & Hview).
      rewrite <- Hview in Hv.
      destruct (invocation_run_projects keq S program s ls after Hrun) as [suffix Hsuffix].
      assert (Reach : IReachable keq S program (underlying S after)).
      { exists (prefix ++ suffix). now rewrite (irun_cat keq S program), Start. }
      pose proof (iwf_reachable keq S program (underlying S after) Reach) as W.
      destruct (provider_outlives keq S Table (underlying S after) child f k p W Hf Hv)
        as (binding & provider & Hbind & Hpid & _ & Hprovider & HI).
      exists binding, provider. now repeat split.
    Qed.
  End Prefixes.
End Holds.

Print Assumptions ordinary_step_preserves_pin.
Print Assumptions unsettled_step_preserves_pin.
Print Assumptions owner_cleanup_requires_physical_absence.
Print Assumptions recorded_admission_opens_physical_pin.
Print Assumptions unsettled_prefix_preserves_pin.
Print Assumptions unsettled_prefix_keeps_exact_provider.
