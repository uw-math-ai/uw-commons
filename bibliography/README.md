# University of Washington mathematics bibliography

This catalog tracks mathematical papers, preprints, books, textbooks, technical reports, theses, and accessible lecture notes produced at or through the University of Washington. It covers faculty, students, postdocs, visitors, and work produced through UW programs, including contributors based elsewhere. The collection includes work from Seattle, Bothell, and Tacoma and work in mathematics, applied mathematics, statistics, biostatistics, and related areas. A work can qualify through any department.

The catalog is cumulative. Each entry describes the evidence available for the work. [Coverage and query counts](coverage.json) document which sources have been harvested and distinguish the size of the catalog from the size of the UW corpus.

## Find a work

- [Books, textbooks, and lecture notes](books.md)
- [Catalog records by decade](records/)
- [Source and coverage notes](SOURCES.md)

Every line in `records/*.jsonl` is a self-contained JSON object. Search from the repository root.

```sh
rg -i 'riemannian manifolds|branko grünbaum' bibliography/records
jq -r 'select(.type == "doctoral-dissertation") | [.year, .title, .links[0], .venue] | @tsv' bibliography/records/*.jsonl
```

A record gives the title, known authors, publication year, work type, and venue or holding institution when known. Work links can point to a DOI, publisher, preprint, archive copy, or stable library record. Access depends on the destination. With no work link, the entry still gives its venue or whatever citation facts the source supplies. The `evidence` array always gives the source used to identify or associate the work with UW. Unknown dates, author lists, and venues use `null` or an empty list.

An `indexed-affiliation` match uses OpenAlex’s affiliation and topic inference. These records are discovery leads when the title, subject, or UW connection is ambiguous. Other evidence includes a printed UW mathematics affiliation, a degree roster, an institutional deposit, a program’s publication record, and a bibliography in a documented appointment window. These sources can overlap. Distinct editions, preprints, and published versions can have separate entries. [OpenAlex authorship documentation](https://help.openalex.org/data/authorships/)

An entry can list `related_works` with the other catalog ID, the URL, and the basis for the association. When the index lists a UW thesis as a repository location for a separate DOI-identified work, the thesis link is recorded there and the works retain their own citations.

## Update the catalog

Keep hand-researched entries in `curated.jsonl`. Retain a source link that supports the UW connection and work identity. Where only a citation or holding is available, include it. For a reviewable batch, report retrieved and published counts and note any ambiguous source matches.

The import tools keep source snapshots outside the tracked catalog. Completed downloads resume from their checkpoints if rerun in the same directory. To refresh the catalog, start with a new, empty snapshot directory and harvest the full set of sources documented in the previous coverage manifest. Build against a separate output directory when exploring a partial source snapshot. The publication build checks completeness before changing the catalog. Use `--allow-partial` only for an explicitly recorded source slice. A partial slice cannot overwrite broader published coverage.

```sh
python3 -m pip install -r bibliography/tools/requirements.txt
snapshot=".lake/bibliography-sources-$(date -u +%Y-%m-%d)"
python3 bibliography/tools/harvest_researchworks.py "$snapshot/researchworks"
python3 bibliography/tools/harvest_researchworks.py "$snapshot/researchworks-subjects" --subjects
python3 bibliography/tools/department_sources.py "$snapshot"
# Harvest each OpenAlex partition and historical source listed in SOURCES.md.
python3 bibliography/tools/build_catalog.py "$snapshot"
python3 bibliography/tools/verify_catalog.py
```
