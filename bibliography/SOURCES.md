# Sources and coverage

## Publication index

The OpenAlex queries in [coverage.json](coverage.json) use the University of Washington’s ROR-linked institutional lineage, `I201448701`. The primary harvest includes every work with a Mathematics field topic returned across five year partitions, including unknown years. The catalog keeps publication genres and other potentially relevant cited material, with the index classification on each record. The adjacent harvest includes primary topics in computational mathematics, operations research, statistics and probability, nonlinear physics, mathematics education, mathematical logic, econometrics, and selected areas of control and verification where the index does not assign a Mathematics topic. [University of Washington ROR record](https://ror.org/00cvxb145) · [OpenAlex filters](https://help.openalex.org/api/filtering/) · [OpenAlex data license](https://help.openalex.org/access/pricing/)

The query URL, number of pages, distinct rows retrieved, and count reported by the source are recorded for each partition. Append the criteria from the corresponding query after the UW lineage clause when invoking `harvest_openalex.py`. One command for the earliest partition follows.

```sh
python3 bibliography/tools/harvest_openalex.py .lake/bibliography-sources/math-before-1990 'topics.field.id:26,publication_year:<1990'
```

OpenAlex uses the name of the sponsoring university or one of its constituent institutions as evidence when it is in the matched author’s affiliation record. Historical source metadata can mistake a person or institution mentioned in an article for a byline. Secondary topics and adjacent fields also produce ambiguous mathematical matches. Check the original paper or a departmental source when deciding whether a record belongs in a formalization project.

## UW and author sources

- UW Libraries’ ResearchWorks OAI-PMH feed supplies dissertation, thesis, e-print, report, and faculty-paper records. The harvest covers twelve named collections including Mathematics, Applied Mathematics, Statistics, Biostatistics, Quantitative Ecology, Operations Management, and undergraduate mathematics honors theses. [ResearchWorks publishing information](https://lib.uw.edu/research-services/publishing/sharing-and-publishing-your-work/online-publishing-platforms/?tab=researchworks) · [Repository metadata endpoint](https://digital.lib.washington.edu/server/oai/request?verb=Identify)
- Departmental degree rosters include print-era and undigitized work, with supervisors and linked dissertations when available. [Applied Mathematics dissertations](https://amath.washington.edu/phd-dissertations) · [Statistics dissertations](https://stat.uw.edu/academics/theses)
- The archive of the UW math REU provides student manuscripts and senior theses, including work by visitors. The NRCSE report archive supplies technical papers in statistics. [UW Mathematics REU](https://sites.math.washington.edu/~reu/db/year.php) · [NRCSE technical reports](https://sites.stat.washington.edu/NRCSE/research/reports.html)
- Departmental book and publication listings, author bibliographies, title pages, and publisher and library records supplement affiliation data. [Applied Mathematics faculty books](https://amath.washington.edu/research/faculty-books) · [Statistics faculty books](https://stat.uw.edu/research/faculty-books) · [Mathematics department publications](https://math.washington.edu/research/publications) · [Math AI Lab publications](https://ai.math.uw.edu/research/) · [Rockafellar bibliography](https://sites.math.washington.edu/~rtr/papers.html) · [Lee bibliography](https://sites.math.washington.edu/~lee/Research/papers.html)

## Gaps in verified coverage

The complete historical roster and its publication record still need reconstruction. Particular gaps include print-only mathematics dissertations and reports, early institutional monograph series, mathematics published outside mathematics departments, older textbooks with no affiliation fields, and undergraduate projects that circulated privately or lacked permanent deposits. The sources above cannot establish the full universe of those works. National library records and author bibliographies can corroborate works found in historic catalogs, appointment rosters, and physical archival finding aids.

Relevant records for matching include the [UW General Catalog archive](https://www.washington.edu/students/gencat/archive/), [University Archives faculty papers](https://guides.lib.uw.edu/research/uarchives), [Mathematics department newsletters](https://math.washington.edu/mathematics-newsletter), and [UW Libraries mathematics book and thesis guidance](https://guides.lib.uw.edu/research/math/books). The existence of an archive is distinct from having extracted its individual records.

## Historical supplements

[The appointment-window ledger](author-windows.json) identifies six early mathematicians with a documented UW appointment and disambiguated OpenAlex author identities. The search records include works published within each ledger window even when the index lacks a UW affiliation. These are leads for confirming where a particular work was produced. The primary bibliographic notices for the earliest UW mathematics series add individual contributions with their volume or issue when a separate item link is unavailable. [UW Press series list from 1934](https://www.morageology.com/pubs/80.pdf#page=82)

The Mathematics department’s graduation announcements and newsletters add dissertation titles and advisors, including titles omitted by the electronic repository. The manifest records results per issue. The first newsletter extraction covers entries with explicitly labeled, quoted titles in the doctorate sections. Other graduation-list layouts and issues without usable text require further extraction. [Mathematics newsletter index](https://math.washington.edu/mathematics-newsletter) · [Department graduation announcements](https://math.washington.edu/news/alumni)
